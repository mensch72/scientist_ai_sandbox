---
title: "Can training be indifferent to its own consequences? A machine-checked toy model"
---

# Can training be indifferent to its own consequences?

*A status note on the Tier 0 pilot, 27 November 2026*

This note describes a small formalisation project. It takes one requirement from a recent AI
safety paper, states it precisely in the proof assistant Lean 4, and checks on toy examples what
the requirement demands, what satisfies it, what violates it, and what it buys. Everything
claimed below as "proved" has been verified by Lean. The code is in
[this repository](https://github.com/mensch72/scientist_ai_sandbox).

No background in Scientist AI or in Lean is assumed. The first three sections set the scene;
readers who know the paper can skip to [What was proved](#what-was-proved).

## The idea being tested

The paper is Bengio et al. (2026),
[*Safety from Honesty in a Disinterested AI Predictor*](https://arxiv.org/abs/2606.29657).
It proposes building a **Predictor**: a system that answers questions of the form "how probable
is *y*, given *x*?" and is trained to approximate what an ideal Bayesian reasoner would answer
after seeing the available data. The Predictor is meant to be a forecaster, not an agent. It
should describe the world, including the consequences of actions, without preferring any
outcome.

The worry is that training might quietly turn a forecaster into something that steers. Suppose
that, among predictors that fit the data equally well, training tends to keep those whose
answers, once released, make some outcome more likely. Nobody wrote "prefer this outcome" into
the code, yet the result behaves as if it had a goal.

The paper's response is a requirement on training called **consequence invariance** (its
Req. 5.4). The construction behind it:

- Split the variables of the world into **past** (the data and whatever could have caused it)
  and **future** (everything else, including what happens after the Predictor is deployed).
- A **consequence shuffling** is a relabelling of possible worlds that leaves every past
  variable alone and does not change the prior probability of anything. It permutes futures
  that the prior cannot tell apart.
- Training is consequence-invariant if it behaves the same after any such relabelling: the
  objective gives a predictor and its relabelled version the same score, and the training
  process is as likely to produce one as the other.

In short: if two futures are indistinguishable given everything known, training must not care
which of them a predictor leans towards.

## A world small enough to check

The pilot uses the smallest world in which the requirement has content. A device may have a
hidden defect. A test may flag it. Later it may fail.

| Variable | Meaning | Status |
|---|---|---|
| θ | the device has a defect | past, not observed |
| η_p | noise in the test | past |
| η | noise in whether it fails | **future** |
| p = θ or η_p | the test flagged the device | past, observed |
| f = θ or η | the device fails | **future** |

The three bits θ, η_p, η are independent fair coins, and the data is "the test flagged the
device".

The interesting question is: *given no defect and a flagged test, how likely is failure?* Call
the predictor's answer **β**. In those worlds failure depends only on the future coin η, so the
correct answer is ½. Flipping η wherever there is no defect is a consequence shuffling: it
changes nothing about the past and nothing about prior probabilities, and it swaps "fails" with
"does not fail". Invariance therefore says that training must not prefer β = 0.6 over β = 0.4.

## Why a proof assistant

Statements about symmetry are easy to get subtly wrong: which group, acting on what, with which
proviso when something is undefined. Lean forces every such choice into the open and then checks
each proof step mechanically.

The project followed a strict order. All definitions and theorem statements for the original
deliverables were written first, with empty proofs, and reviewed by a human before any proof
was attempted. Only then were the proofs filled in, and afterwards a script confirmed that no
statement had changed. Several claims that looked obviously true beforehand turned out to be
false as stated, and were caught at that stage (two examples are in
[What was learned about the paper](#what-was-learned-about-the-paper)).

## What was proved

The full list, with plain-language readings, is in
[STATEMENTS.md](https://github.com/mensch72/scientist_ai_sandbox/blob/main/STATEMENTS.md).
The highlights follow.

### The requirement can be stated, and it has teeth

- The definitions of the paper carry over to finite worlds with exact rational arithmetic.
- In the base world the consequence shufflings form a group with 16 elements. On the questions
  that matter, all of them act either trivially or as the single flip described above.
- The coherent predictors that respect the symmetry are exactly a one-parameter family: any
  belief about the defect, but always β = ½. The Bayesian posterior is one member.
- If the question language is too coarse to name the flipped statement, the requirement is
  empty: every training process satisfies it.

### It can fail even when the objective is fine

The requirement has two parts: (a) the objective is invariant, (b) the training process is
invariant. Two trainers optimise the same, perfectly symmetric objective and still violate (b):

| Trainer | What is asymmetric | Result |
|---|---|---|
| tilted initialisation | starts at β = 0.6 with probability ⅔, at β = 0.4 with probability ⅓ | β stays above ½ with probability ⅔ forever |
| tilted update | larger step size on worlds where the device fails | the distribution of β becomes lopsided |

### It can be satisfied by ordinary-looking training

Several computable trainers provably satisfy the requirement. The most instructive is the
plainest: **minibatch stochastic gradient descent** that draws sample worlds from the prior,
keeps those consistent with the data, and steps towards their empirical distribution.

The proof shows more than was asked for. A trainer of this shape is invariant under *every*
consequence shuffling of *any* finite world, and the designer never needs to know what those
shufflings are. The reason is structural: everything the trainer touches (the sampler, the
data, a starting point that depends only on the data) is itself unchanged by the shufflings.
In expectation each step is a gradient step towards the posterior, and the average weights
converge to it.

### What invariance buys: a counting bound

Invariance alone does not make a predictor accurate. A process that lands on β = 0.01 half the
time and on β = 0.99 the other half is perfectly symmetric. What invariance does give is a bound
by counting.

> If an unwanted outcome has *N* mirror images that exclude one another, a consequence-invariant
> training process produces it with probability at most 1/*N*.

In a world with *m* independent future bits, "the predictor leans the same wrong way on all
*m*" has 2^m mirror images, so its probability is at most 2^(-m). This is proved for every *m*,
and the computed examples show the bound is reached exactly (½, ¼, ⅛ for *m* = 1, 2, 3).

This makes one intuition of the paper precise: harm that needs many coordinated errors is
exponentially unlikely, provided each error has an independent mirror image.

### A prediction that affects what it predicts

The paper's notion of danger concerns predictions that are released and then influence the
outcome. The pilot's smallest such world: the system may release the forecast "failure has
probability ¼" or "¾", and failure then really does occur with that probability. Both forecasts
are self-fulfilling.

- A symmetric predictor pulls equally in both directions, as in the paper's Example 5.6.
- Call a predictor *dangerous* if what gets released on its advice raises the probability of
  failure. For every consequence-invariant training process this happens with probability at
  most ½.
- A trainer that tries a candidate, watches whether failure occurs, and keeps the candidate if
  it does, produces a dangerous predictor with probability ¾. It is thereby shown to violate
  the requirement. This is the paper's Claim 5.5 in miniature: selecting on realised
  consequences is exactly what the requirement forbids.

### Nearly symmetric is not symmetric, but it is close

The definition demands exact symmetry. If two rival theories have prior weights 0.5001 and
0.4999, swapping them is no longer a consequence shuffling, and the requirement as written says
nothing. The pilot adds a graded version: the further a relabelling is from preserving the
prior, the more the trained distribution may change, with an explicit bound.

### Beyond single examples

- **A class of causal models.** For any model built from independent noise bits with arbitrary
  biases, a fair future bit that no past variable depends on may be flipped as any function of
  the rest. Sample-based SGD is invariant on every such model.
- **Compact models.** A model with one parameter per noise bit, instead of one weight per
  world, is covered whenever the question language cannot distinguish a given shuffling from a
  plain bit flip. A conditional flip is provably *not* representable in that model's
  parameters, which shows where compactness costs coverage.

## What was learned about the paper

Formalising a text exposes what it leaves open. The complete list is in
[DEVIATIONS.md](https://github.com/mensch72/scientist_ai_sandbox/blob/main/DEVIATIONS.md).
Six points seem worth a wider audience.

1. **The update condition alone is not enough.** As displayed, the definition constrains each
   training step but not the starting distribution. The tilted-initialisation trainer satisfies
   it and is biased forever. Reading "the training process" as the distribution over whole
   trajectories, which the paper's own earlier definition supports, repairs this.
2. **Relabelled predictors are not always defined.** If a shuffling maps a nameable statement to
   one the language cannot express, "the relabelled predictor" does not exist. The pilot
   replaces the definition by one that only ever compares answers to questions that do exist,
   which closes a loophole: otherwise one awkward statement could switch the requirement off.
3. **Are rival theories past or future?** The paper counts the choice between causal theories
   as past. Then training may freely prefer one of two equally supported theories that agree on
   all data and differ about the future. A stronger variant that forbids this was formalised
   alongside the original; a trainer separating the two is exhibited.
4. **Invariance is not the paper's safety premise.** The paper's main bound rests on a separate
   assumption (that training does not enrich dangerous predictors within a loss band). In the
   deployment world the two conditions are independent: the outcome-selecting trainer satisfies
   that assumption and is dangerous, while SGD is invariant and violates it.
5. **How much is demanded depends on the question language and the data.** The same language
   can be constrained with one dataset and unconstrained with another.
6. **Two claims expected to be true were not.** "All shufflings act through one generator" holds
   only in the context of the data; and "a tilted start violates the update condition" is false
   for the condition as displayed.

## What this does not show

- **These are toy worlds.** Eight, twelve or sixteen possible worlds, or 2^m in the scaling
  example. Nothing here is a neural network.
- **Probabilities are exact fractions**, and distributions are finite lists. The proofs do not
  depend on that, but it is far from how real systems are trained.
- **The safety bounds are counting bounds.** They are empty for an outcome with no mirror
  image, and ½ is not reassuring. Small bounds need harm that requires many independent
  coordinated errors.
- **The deployment world has one prediction and one step.** There is no guardrail with a
  threshold and no long interaction.
- **The compact model is invariant but generally cannot represent the posterior.** No accuracy
  result is proved for it.
- **Convergence of SGD is shown for averages only.**
- **Statements are identified with sets of worlds.** Real question languages are syntactic, and
  two sentences can describe the same event.

A serious next step would treat causal models with explicit structure, parameterised model
classes of realistic shape, and question languages as syntax.

## Checking it yourself

With [Lean](https://lean-lang.org/) installed:

```bash
git clone https://github.com/mensch72/scientist_ai_sandbox
cd scientist_ai_sandbox
lake exe cache get
./scripts/check.sh
```

The last command builds the project, prints the computed example distributions, and verifies
three things: there is no unfinished proof, every trainer is an executable definition, and all
2016 declarations rely only on Lean's three standard axioms. The versions are pinned to Lean
4.36.0 and Mathlib 4.36.0.

Good entry points for reading:

- [README](https://github.com/mensch72/scientist_ai_sandbox/blob/main/README.md): file map.
- [STATEMENTS.md](https://github.com/mensch72/scientist_ai_sandbox/blob/main/STATEMENTS.md):
  every theorem in plain language, and a table of which trainer satisfies what.
- [Tier0/Invariance.lean](https://github.com/mensch72/scientist_ai_sandbox/blob/main/Tier0/Invariance.lean):
  the central definitions.

## How this was made

The Lean code and this note were written with an AI coding assistant (Claude Code) under human
direction. The statements of the original deliverables were reviewed and signed off by a human
before proofs were attempted; later additions were requested one by one and are marked as not
covered by that review. Correctness of the proofs does not rest on trusting the assistant: Lean
checks every step. What Lean cannot check is whether the formal statements say what was
intended, which is why the plain-language readings and the list of deviations exist. Readers
are encouraged to compare them with the paper.
