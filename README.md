# Tier 0 pilot: consequence-invariant training on finite worlds

A Lean 4 formalisation of Def. 5.1, Def. 5.2 and Req. 5.4 of Bengio et al. (2026), "Safety from
Honesty in a Disinterested AI Predictor" (arXiv:2606.29657v2), on finite worlds with rational
probabilities, together with computable trainers that provably satisfy the requirement, trainers
that provably violate it, and the quantitative statements the requirement supports.

Everything is proved; there is no `sorry`.

## Where to start

* [Status note](https://mensch72.github.io/posts/2026-11-consequence-invariance-lean/) — an
  introduction for readers new to the paper or to Lean.
* `STATEMENTS.md` — every theorem with a plain-language reading and its paper reference. Its
  guide lists the topics and has a table of which trainer satisfies what.
* `DEVIATIONS.md` — departures from the paper (F), findings about the paper (P), what restricts
  scaling (S), and adjustments to the task (T).
* `Tier0/Basic.lean`, `Tier0/Invariance.lean` — the definitions.

## Files

| File | Content |
|---|---|
| `FinDist`, `FinDistLemmas`, `Close` | Finite rational distributions; equivalence and total-variation closeness |
| `Basic`, `Invariance` | Worlds, the group of Def. 5.1, languages, predictors, Def. 5.2, Req. 5.4, lifting lemmas, Prop. 5.3 |
| `Trainer`, `BaseTrainer`, `SampleTrainer` | Brier trainer (random and fixed symmetric initialisation), single-sample trainer |
| `ToyWorld`, `InvariantPredictors`, `Counterexample` | Base world: group structure, invariant predictors, counterexamples |
| `TwoTheories`, `TwoTrainer`, `TwoFullGroup` | Two theories: both groups, the swap, trainers |
| `SGD`, `Scalable` | Sample-based training without listing the group; minibatch SGD; a two-parameter model |
| `SiblingBound`, `Bits` | Counting bound `1/N`; the bound `2⁻ᵐ` for `m` future bits |
| `Approx` | Approximate invariance |
| `Deployment`, `LossBands` | A deployed prediction that affects its outcome; Thm. 5.26 and its premise |
| `SCM`, `MeanField` | Structural causal models with independent noise bits; product-form models |
| `Objectives`, `Convergence` | Partial-action invariance of objectives; convergence to the posterior |
| `DataSGD`, `DataExamples` | Minibatch SGD that draws its batches from the observed data; a world in which the data teach something |
| `DataGroup`, `DataGroupBase` | Relabellings that fix only the data instead of the whole past; in the base world they add nothing |
| `Ratio` | The graded requirement in multiplicative form: answers within the factor `ρ²`, at every step |
| `Coupling`, `CoupledRuns`, `CoupledSGD` | Two coupled runs of the simulation-based trainer: a bound on single runs that does not grow with time |
| `Demo`, `DemoFullGroup`, `Check` | `#eval` demos; build-time axiom and computability checks |

## Build and check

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

`Tier0/DemoFullGroup.lean` is outside the default build because it takes about two minutes:

```bash
lake build Tier0.DemoFullGroup
```
