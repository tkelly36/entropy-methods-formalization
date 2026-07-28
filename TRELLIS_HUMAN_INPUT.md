# Human Input

## Source and scope

Treat `paper/main.tex` as the source of truth. The project contains three
formalization sections only:

1. the complete finite entropy package stated there;
2. Radhakrishnan's Brégman proof;
3. Luria's hypergraph perfect-matching proof.

The source papers are references, not repository content:

- Samotij, <https://arxiv.org/abs/2607.24414>;
- Radhakrishnan, <https://doi.org/10.1006/jcta.1996.2727>;
- Luria, <https://arxiv.org/abs/1705.05225>.

Do not copy the PDFs into the project.

## Notation

In the Luria section, `k` is always the uniformity and `d` is always the
degree. Luria's original paper uses the opposite letters. Do not silently
revert to the paper's notation.

## Hierarchy

Build reusable modules in this order:

1. finite probability laws and induced laws of variables;
2. Shannon entropy with `0 log 0 = 0`;
3. conditional laws and entropy with explicit null fibers;
4. finite chain rules, conditional support bounds, and entropy under
   deterministic encodings;
5. finite relative entropy, equality cases, and data processing;
6. conditioning and subadditivity, including equality cases;
7. binary entropy and the binomial-tail estimate;
8. randomised chain rule and relative rank;
9. Brégman--Minc;
10. finite uniform hypergraphs, codegree, and perfect matchings;
11. Luria's bad-edge and availability lemmas;
12. the entropy integral and its limit;
13. the quantified Luria theorem.

Keep Section 1 independent of matrices and hypergraphs. Keep Section 2
independent of the Luria-specific hypergraph interfaces.

## Exact asymptotics

The main Luria target is the eventual-ε theorem in the source note. Do not
encode `o(1)` as an undefined symbol or an unquantified predicate. Any
equivalent filter/limit formulation must retain the exact sequence
hypotheses and make the equivalence transparent in its TeX node.

## Axioms and blockers

No project axiom is approved. Preserve every genuine correspondence,
soundness, Lean, analysis, or infrastructure blocker. In particular, do not
assume the continuous-priority integral or the small-codegree integral limit.
