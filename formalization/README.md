# Completed formalization artifact

This is the checked Lean/Trellis artifact generated from `../paper/main.tex`.
The completed tablet has 140 nodes and covers all nine registered paper
targets, including `BregmanMinc` and `LuriaPerfectMatchings`.

Build the root tablet from this directory with:

```text
lake build Tablet
```

`Tablet.lean` is the public import surface. Each node in `Tablet/` has paired
Lean and natural-language TeX files. The correspondence, faithfulness,
soundness, substantiveness, deviation, and approved-axiom reports record the
release checks. The public viewer in `../docs/` also includes per-target axiom
output and links back to these sources. Downstream projects should use the
collision-free package in `../library/`, which republishes these declarations
under `EntropyMethodsFormalization`.

`legacy-bregman-entropy/` preserves the superseded Bregman-only tablet as an
advisory migration reference. It is deliberately outside the active tablet
and must not be treated as checked Lean.
