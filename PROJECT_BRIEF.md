# Entropy Methods Formalization

## Objective

Build a reusable finite-entropy library in Lean and use it to formalize:

1. Radhakrishnan's entropy proof of the Brégman--Minc theorem;
2. Luria's asymptotic upper bound for perfect matchings in regular uniform
   hypergraphs with small codegrees.

The source of truth is `paper/main.tex`. It is independently written and
links to, but does not reproduce, the source papers.

## Requested organization

- Section 1: finite entropy and all listed elementary facts, equality cases,
  binary entropy, relative entropy, and data processing.
- Section 2: the randomised chain rule and Brégman's theorem.
- Section 3: Luria's proof of the small-codegree hypergraph matching bound.

Use `k` for hypergraph uniformity and `d` for vertex degree throughout.

## Paper targets

The configured Trellis main-result targets are:

- `thm:entropy-chain-rule`
- `thm:relative-entropy-nonnegative`
- `thm:data-processing`
- `thm:conditioning-reduces-entropy`
- `thm:entropy-subadditivity`
- `thm:conditional-entropy-subadditivity`
- `thm:binary-entropy-binomial-tail`
- `thm:bregman-minc`
- `thm:luria-perfect-matchings`

Trellis only accepts `theorem` environments as configured paper targets.
The following labeled proof-bearing statements are nevertheless mandatory
members of those targets' formalization closure:

- `prop:entropy-range-bound`
- `prop:conditional-entropy-range-bound`
- `lem:entropy-pair-chain-rule`
- `prop:entropy-deterministic-map`
- `lem:entropy-relative-uniform`
- `lem:subadditivity-relative-entropy`
- `lem:randomised-chain-rule`
- `lem:uniform-relative-rank`
- `lem:luria-bad-edges`
- `lem:luria-availability`
- `lem:luria-entropy-integral`
- `lem:luria-integral-limit`

Definitions carrying mathematical content must be separate reusable nodes,
even though they are not all configured as main-result targets.

## Exact Luria interface

For fixed `k ≥ 2`, formalize sequences of finite `k`-uniform,
`d_m`-regular hypergraphs `H_m` on `n_m ≥ 1` vertices. If

- `d_m → ∞`, and
- `Δ₂(H_m) / d_m → 0`,

then for every `ε > 0`, eventually

```text
M(H_m) ≤ exp ((n_m / k) * (log d_m - (k - 1) + ε)).
```

Natural quantities are coerced to reals in the analytic statement. This is
the explicit quantified reading of Luria's `((1+o(1)) d/e^(k-1))^(n/k)`.

## Mathlib frontier

Pinned environment from the established Trellis projects:

- Lean `v4.30.0-rc1`;
- Mathlib revision `a090f46da78e9af11fee348cd7ee47bf8dd219d2`.

The audit found `Real.negMulLog`, binary and q-ary entropy, measure-theoretic
KL divergence, finite PMF/probability infrastructure, permutations,
integration, asymptotics, and `Matrix.permanent`. It did not find a reusable
finite-random-variable Shannon entropy and conditional entropy API with the
chain rule, equality cases, and finite support bound. Those are deliverables,
not assumed inputs.

## Soundness policy

No extra axiom is pre-approved. Do not replace:

- null-fiber conventions;
- independence or conditional-independence equality cases;
- continuous-priority averaging;
- Jensen's inequality;
- the bad-edge double count;
- the integral limit; or
- the eventual-ε quantifiers

by opaque assumptions. Record a genuine blocker if the current Mathlib
surface is insufficient.

## Future scope

Do not add the applications or corollaries yet. The repository should be
organized so later sections can cover deductions from Luria's theorem and
the Dai--Divoux--Kelly partite setting without revising the foundational
entropy interfaces.
