# Legacy Bregman entropy tablet

This directory preserves the final tablet from the superseded
`bregman-entropy` Trellis project at commit `cd42df3`. That supervisor was
stopped at `TheoremStating / VerifyCorr`, cycle 2. These files are an advisory
migration reference; they are not part of the active Lean build.

The strongest candidates to adapt are:

- `Tablet/EntropyChainRule.tex`, which contains the complete finite-family
  chain-rule and random-order averaging proof plan (its repaired statement
  had not yet received the final correspondence recheck when the run stopped);
- `Tablet/UniformRelativeRank.{lean,tex}`, which records the relative-rank
  interface needed in Radhakrishnan's argument;
- `Tablet/ConditionalEntropySupportBound.{lean,tex}`, which records the
  positive-support-fiber form of the conditional range estimate;
- `Tablet/PointProbability.lean`, which records an induced-law construction
  to re-express using the active `FiniteProbabilityLaw.mass` interface;
- `Tablet/Preamble.lean`, solely as a record that the later matrix proof will
  need the Mathlib permanent and real-power imports.

The old project represented random variables over a separate finite sample
space, whereas the active entropy project is developing a law-centred
interface based on `FiniteProbabilityLaw`. Do not import or copy these nodes
unchanged. Translate useful arguments into the active definitions and preserve
`paper/main.tex` as the correspondence source of truth.

In particular, do not port the old `FiniteProbability`, `FiniteEntropy`, or
`ConditionalEntropy` declarations. The active law-based definitions supersede
them. `EntropySupportBound` and `UniformEntropy` are subsumed by the stronger
active range theorem with equality cases. The old `BregmanMinc.lean` also uses
an `if`-packaged zero-row branch, whereas the active manuscript deliberately
separates that branch to avoid a `1/0` interface.

This snapshot is incomplete: six Lean theorem/lemma files still contain
`sorry`, and several TeX files are explicitly marked `SKETCH:`. Four
foundational definition nodes were Lean-closed, but their API is superseded.
Nothing in this directory is an approved axiom or a completed proof.
