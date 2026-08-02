# Finite entropy methods for matchings

This standalone repository develops a reusable finite-entropy library in
Lean and applies it to two matching-counting theorems:

- Radhakrishnan's entropy proof of the Brégman--Minc permanent bound;
- Luria's asymptotic upper bound for perfect matchings in regular uniform
  hypergraphs with small codegrees.

The explanatory manuscript is independently written from the cited sources.
The repository links to the papers and does not contain journal or arXiv PDF
copies.

The authoritative repository is hosted on
[Georgia Tech GitHub Enterprise](https://github.gatech.edu/tkelly36/entropy-methods-formalization).
The [GitHub.com repository](https://github.com/tkelly36/entropy-methods-formalization)
is its public mirror.

## Sources

- [Wojciech Samotij, *Entropy methods in combinatorics*](https://arxiv.org/abs/2607.24414)
- [Jaikumar Radhakrishnan, *An entropy proof of Bregman's theorem*](https://doi.org/10.1006/jcta.1996.2727)
- [Zur Luria, *New bounds on the number of n-queens configurations*](https://arxiv.org/abs/1705.05225)

## Organization

- `paper/` contains the self-contained three-section source manuscript.
- `formalization/` contains the completed, buildable Lean/Trellis artifact;
  its `legacy-bregman-entropy/` subdirectory preserves the stopped,
  superseded tablet as an explicitly non-buildable migration reference.
- `library/` republishes the checked declarations under the collision-free
  `EntropyMethodsFormalization` namespace for pinned downstream imports.
- `docs/` contains the static completed-run formalization viewer.
- `PROJECT_BRIEF.md` fixes the target registry and exact asymptotic interface.
- `TRELLIS_HUMAN_INPUT.md` records the formalization hierarchy and soundness
  policy.

Section 1 contains finite entropy, conditional entropy, equality cases,
binary entropy, relative entropy, and data processing. Section 2 contains the
randomised chain rule and Brégman's theorem. Section 3 contains Luria's proof,
using `k` for uniformity and `d` for degree.

The Luria theorem is stated without informal `o(1)` notation: for every
positive `ε`, the required upper bound holds eventually along every sequence
whose degrees tend to infinity and whose maximum-codegree/degree ratio tends
to zero.

The [completed formalization viewer](https://tkelly36.github.io/entropy-methods-formalization/)
shows the nine paper targets, their dependency trees, paired Lean and natural-
language proofs, source links, build metadata, and axiom reports. The archived
live Trellis state remains available locally at
`http://127.0.0.1:3301/trellis/entropy-methods/` when the Trellis VM is running.
