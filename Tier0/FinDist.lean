import Mathlib

/-!
# Finite-support rational distributions

Mathlib's `PMF` is real-valued and noncomputable.  The training processes of this pilot are
finite and exact, so we use a small computable substitute: a distribution is a list of weighted
outcomes.  Nothing here is specific to the paper.
-/

namespace Tier0

/-- A finite-support distribution with rational weights, represented as a list of
(weight, outcome) pairs.  Outcomes may repeat; `prob` adds the weights up. -/
structure FinDist (α : Type*) where
  outcomes : List (ℚ × α)

namespace FinDist

variable {α β : Type*}

/-- The point mass at `a`. -/
def pure (a : α) : FinDist α := ⟨[(1, a)]⟩

/-- Push-forward along `f`. -/
def map (f : α → β) (d : FinDist α) : FinDist β :=
  ⟨d.outcomes.map fun p => (p.1, f p.2)⟩

/-- Sequential composition: draw `a` from `d`, then draw from `k a`. -/
def bind (d : FinDist α) (k : α → FinDist β) : FinDist β :=
  ⟨d.outcomes.flatMap fun p => (k p.2).outcomes.map fun r => (p.1 * r.1, r.2)⟩

/-- The uniform distribution over the entries of a list (with multiplicity). -/
def uniform (l : List α) : FinDist α := ⟨l.map fun a => (1 / (l.length : ℚ), a)⟩

/-- Total weight. -/
def mass (d : FinDist α) : ℚ := (d.outcomes.map Prod.fst).sum

/-- `d` is a probability distribution: nonnegative weights with total weight one. -/
def IsProb (d : FinDist α) : Prop := (∀ p ∈ d.outcomes, 0 ≤ p.1) ∧ d.mass = 1

/-- Probability of the outcome `a`. -/
def prob [DecidableEq α] (d : FinDist α) (a : α) : ℚ :=
  ((d.outcomes.filter fun p => p.2 = a).map Prod.fst).sum

/-- Probability of the event `S`. -/
def probOf (d : FinDist α) (S : α → Prop) [DecidablePred S] : ℚ :=
  ((d.outcomes.filter fun p => S p.2).map Prod.fst).sum

/-- The distinct outcomes that occur in the list. -/
def support [DecidableEq α] (d : FinDist α) : List α := (d.outcomes.map Prod.snd).dedup

/-- The distribution as a table `outcome ↦ probability`, one row per distinct outcome.
Used by the `#eval` demos. -/
def histogram [DecidableEq α] (d : FinDist α) : List (α × ℚ) :=
  d.support.map fun a => (a, d.prob a)

end FinDist

end Tier0
