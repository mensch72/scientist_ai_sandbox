# Tier 0 pilot: consequence-invariant training on a minimal world

A Lean 4 formalisation of Def. 5.1, Def. 5.2 and Req. 5.4 of Bengio et al. (2026), "Safety from
Honesty in a Disinterested AI Predictor" (arXiv:2606.29657v2), on finite worlds, with computable
trainers that provably satisfy the requirement and trainers that provably violate it.

* `STATEMENTS.md` — every theorem with a plain-language reading and its paper reference.
* `DEVIATIONS.md` — departures from the paper, and what turned out ambiguous when formalised.
* `Tier0/` — the Lean sources; start with `Basic.lean` and `Invariance.lean`.

Lean v4.36.0 and Mathlib v4.36.0 (pinned in `lean-toolchain` and `lake-manifest.json`).

```bash
lake exe cache get
```

```bash
./scripts/check.sh
```

The second command checks the sources for `sorry` and similar, builds the project, prints the
demo distributions, and verifies that every construction is compiled and that every declaration
depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
