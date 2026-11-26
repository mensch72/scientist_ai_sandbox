import Tier0.FinDist

/-!
# Lemmas about `FinDist`

Two finite distributions are *equivalent* (`FinDist.Eqv`) if they give the same weight to every
event.  Equivalence is preserved by `map` and `bind`, and it is the same as having equal
point probabilities.  All invariance proofs of the project are calculations with this relation.
-/

namespace Tier0

namespace FinDist

variable {α β γ : Type*}

/-! ## Structural identities (equalities of weighted lists) -/

@[simp] theorem map_outcomes (f : α → β) (d : FinDist α) :
    (d.map f).outcomes = d.outcomes.map fun p => (p.1, f p.2) := rfl

@[ext] theorem ext' {d d' : FinDist α} (h : d.outcomes = d'.outcomes) : d = d' := by
  cases d; cases d'; simp_all

theorem map_map (d : FinDist α) (f : α → β) (g : β → γ) : (d.map f).map g = d.map (g ∘ f) := by
  ext1; simp [List.map_map]

theorem map_id' (d : FinDist α) : d.map (fun a => a) = d := by
  ext1; simp

theorem map_congr {d : FinDist α} {f g : α → β} (h : ∀ p ∈ d.outcomes, f p.2 = g p.2) :
    d.map f = d.map g := by
  ext1
  simp only [map_outcomes]
  exact List.map_congr_left fun p hp => by rw [h p hp]

theorem map_bind (d : FinDist α) (k : α → FinDist β) (f : β → γ) :
    (d.bind k).map f = d.bind fun a => (k a).map f := by
  ext1
  simp [bind, List.map_flatMap, List.map_map, Function.comp_def]

theorem bind_map (d : FinDist α) (f : α → β) (k : β → FinDist γ) :
    (d.map f).bind k = d.bind fun a => k (f a) := by
  ext1
  simp [bind, List.flatMap_map]

theorem pure_map (a : α) (f : α → β) : (pure a).map f = pure (f a) := rfl

theorem uniform_map (l : List α) (f : α → β) : (uniform l).map f = uniform (l.map f) := by
  ext1
  simp [uniform, List.map_map, Function.comp_def]

/-! ## Weights of events and expectations -/

/-- Weight of a Boolean event. -/
def probB (d : FinDist α) (S : α → Bool) : ℚ :=
  ((d.outcomes.filter fun p => S p.2).map Prod.fst).sum

/-- Expectation of a rational function. -/
def expect (d : FinDist α) (g : α → ℚ) : ℚ := (d.outcomes.map fun p => p.1 * g p.2).sum

theorem prob_eq_probB [DecidableEq α] (d : FinDist α) (a : α) :
    d.prob a = d.probB fun x => decide (x = a) := rfl

theorem probOf_eq_probB (d : FinDist α) (S : α → Prop) [DecidablePred S] :
    d.probOf S = d.probB fun x => decide (S x) := rfl

theorem probB_nil (S : α → Bool) : (⟨[]⟩ : FinDist α).probB S = 0 := rfl

theorem probB_cons (p : ℚ × α) (l : List (ℚ × α)) (S : α → Bool) :
    (⟨p :: l⟩ : FinDist α).probB S = (if S p.2 then p.1 else 0) + (⟨l⟩ : FinDist α).probB S := by
  unfold probB
  by_cases h : S p.2 <;> simp [h]

theorem expect_nil (g : α → ℚ) : (⟨[]⟩ : FinDist α).expect g = 0 := rfl

theorem expect_cons (p : ℚ × α) (l : List (ℚ × α)) (g : α → ℚ) :
    (⟨p :: l⟩ : FinDist α).expect g = p.1 * g p.2 + (⟨l⟩ : FinDist α).expect g := by
  simp [expect]

theorem probB_map (d : FinDist α) (f : α → β) (S : β → Bool) :
    (d.map f).probB S = d.probB (S ∘ f) := by
  obtain ⟨l⟩ := d
  induction l with
  | nil => rfl
  | cons p l ih =>
    have : (map f ⟨p :: l⟩ : FinDist β) = ⟨(p.1, f p.2) :: (map f ⟨l⟩).outcomes⟩ := rfl
    rw [this, probB_cons, probB_cons, ih]
    rfl

theorem probB_append (l l' : List (ℚ × α)) (S : α → Bool) :
    (⟨l ++ l'⟩ : FinDist α).probB S = (⟨l⟩ : FinDist α).probB S + (⟨l'⟩ : FinDist α).probB S := by
  simp [probB, List.filter_append]

theorem probB_scale (c : ℚ) (l : List (ℚ × α)) (S : α → Bool) :
    (⟨l.map fun r => (c * r.1, r.2)⟩ : FinDist α).probB S = c * (⟨l⟩ : FinDist α).probB S := by
  induction l with
  | nil => simp [probB]
  | cons p l ih =>
    rw [List.map_cons, probB_cons, probB_cons, ih]
    by_cases h : S p.2 <;> simp [h, mul_add]

/-- The weight of an event under `bind` is the expectation of its conditional weights. -/
theorem probB_bind (d : FinDist α) (k : α → FinDist β) (S : β → Bool) :
    (d.bind k).probB S = d.expect fun a => (k a).probB S := by
  obtain ⟨l⟩ := d
  induction l with
  | nil => rfl
  | cons p l ih =>
    have : (bind ⟨p :: l⟩ k : FinDist β) =
        ⟨((k p.2).outcomes.map fun r => (p.1 * r.1, r.2)) ++ (bind ⟨l⟩ k).outcomes⟩ := by
      ext1; simp [bind]
    rw [this, probB_append, probB_scale, expect_cons, ← ih]

/-- An expectation is determined by the weights of the level sets. -/
theorem expect_eq_sum (d : FinDist α) (g : α → ℚ) (F : Finset ℚ)
    (hF : ∀ p ∈ d.outcomes, g p.2 ∈ F) :
    d.expect g = ∑ v ∈ F, v * d.probB fun a => decide (g a = v) := by
  obtain ⟨l⟩ := d
  induction l with
  | nil => simp [expect_nil, probB_nil]
  | cons p l ih =>
    have hp : g p.2 ∈ F := hF p (by simp)
    have ih' := ih fun q hq => hF q (by simp [hq])
    rw [expect_cons, ih']
    simp only [probB_cons, mul_add, Finset.sum_add_distrib]
    congr 1
    simp only [decide_eq_true_eq, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq F (g p.2)]
    simp [hp, mul_comm]

/-! ## Equivalence of distributions -/

/-- Two distributions are equivalent if they give the same weight to every event. -/
def Eqv (d d' : FinDist α) : Prop := ∀ S : α → Bool, d.probB S = d'.probB S

namespace Eqv

theorem refl (d : FinDist α) : Eqv d d := fun _ => rfl

theorem symm {d d' : FinDist α} (h : Eqv d d') : Eqv d' d := fun S => (h S).symm

theorem trans {d d' d'' : FinDist α} (h : Eqv d d') (h' : Eqv d' d'') : Eqv d d'' :=
  fun S => (h S).trans (h' S)

theorem of_eq {d d' : FinDist α} (h : d = d') : Eqv d d' := h ▸ refl d

/-- Equivalent distributions have equal expectations. -/
theorem expect {d d' : FinDist α} (h : Eqv d d') (g : α → ℚ) : d.expect g = d'.expect g := by
  classical
  let F : Finset ℚ := ((d.outcomes ++ d'.outcomes).map fun p => g p.2).toFinset
  have hF : ∀ p ∈ d.outcomes, g p.2 ∈ F := fun p hp => by
    simp only [F, List.mem_toFinset, List.mem_map, List.mem_append]
    exact ⟨p, Or.inl hp, rfl⟩
  have hF' : ∀ p ∈ d'.outcomes, g p.2 ∈ F := fun p hp => by
    simp only [F, List.mem_toFinset, List.mem_map, List.mem_append]
    exact ⟨p, Or.inr hp, rfl⟩
  rw [expect_eq_sum d g F hF, expect_eq_sum d' g F hF']
  exact Finset.sum_congr rfl fun v _ => by rw [h]

theorem map {d d' : FinDist α} (h : Eqv d d') (f : α → β) : Eqv (d.map f) (d'.map f) :=
  fun S => by rw [probB_map, probB_map, h]

theorem bind {d d' : FinDist α} (h : Eqv d d') {k k' : α → FinDist β}
    (hk : ∀ a, Eqv (k a) (k' a)) : Eqv (d.bind k) (d'.bind k') := fun S => by
  rw [probB_bind, probB_bind, h.expect]
  congr 1
  funext a
  exact hk a S

theorem prob [DecidableEq α] {d d' : FinDist α} (h : Eqv d d') (a : α) :
    d.prob a = d'.prob a := by
  rw [prob_eq_probB, prob_eq_probB]; exact h _

theorem probOf {d d' : FinDist α} (h : Eqv d d') (S : α → Prop) [DecidablePred S] :
    d.probOf S = d'.probOf S := by
  rw [probOf_eq_probB, probOf_eq_probB]; exact h _

end Eqv

/-- The weight of an event is the sum of the point probabilities of its elements. -/
theorem probB_eq_sum [DecidableEq α] (d : FinDist α) (S : α → Bool) (F : Finset α)
    (hF : ∀ p ∈ d.outcomes, p.2 ∈ F) :
    d.probB S = ∑ a ∈ F, if S a then d.prob a else 0 := by
  obtain ⟨l⟩ := d
  induction l with
  | nil => simp [probB_nil, prob_eq_probB]
  | cons p l ih =>
    have hp : p.2 ∈ F := hF p (by simp)
    have ih' := ih fun q hq => hF q (by simp [hq])
    have key : (if S p.2 then p.1 else 0) =
        ∑ a ∈ F, if p.2 = a then (if S a then p.1 else 0) else 0 := by
      rw [Finset.sum_ite_eq F p.2 fun a => if S a then p.1 else 0]
      simp [hp]
    rw [probB_cons, ih', key, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [prob_eq_probB, probB_cons, decide_eq_true_eq]
    by_cases h1 : S a <;> by_cases h2 : p.2 = a <;> simp [h1, h2]

/-- Distributions with equal point probabilities are equivalent. -/
theorem eqv_of_prob [DecidableEq α] {d d' : FinDist α} (h : ∀ a, d.prob a = d'.prob a) :
    Eqv d d' := fun S => by
  let F : Finset α := ((d.outcomes ++ d'.outcomes).map Prod.snd).toFinset
  have hF : ∀ p ∈ d.outcomes, p.2 ∈ F := fun p hp => by
    simp only [F, List.mem_toFinset, List.mem_map, List.mem_append]
    exact ⟨p, Or.inl hp, rfl⟩
  have hF' : ∀ p ∈ d'.outcomes, p.2 ∈ F := fun p hp => by
    simp only [F, List.mem_toFinset, List.mem_map, List.mem_append]
    exact ⟨p, Or.inr hp, rfl⟩
  rw [probB_eq_sum d S F hF, probB_eq_sum d' S F hF']
  exact Finset.sum_congr rfl fun a _ => by rw [h]

theorem eqv_iff_prob [DecidableEq α] {d d' : FinDist α} :
    Eqv d d' ↔ ∀ a, d.prob a = d'.prob a := ⟨fun h a => h.prob a, eqv_of_prob⟩

/-- Reordering the list of outcomes gives an equivalent distribution. -/
theorem eqv_of_perm {l l' : List (ℚ × α)} (h : l.Perm l') :
    Eqv (⟨l⟩ : FinDist α) ⟨l'⟩ := fun _ =>
  ((h.filter _).map _).sum_eq

/-- Pushing forward along an injective map does not merge outcomes. -/
theorem prob_map_of_injective [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (d : FinDist α) (a : α) : (d.map f).prob (f a) = d.prob a := by
  rw [prob_eq_probB, probB_map, prob_eq_probB]
  congr 1
  funext x
  simp [hf.eq_iff]

/-- Equivalence can be tested after an injective push-forward. -/
theorem eqv_of_map_injective {f : α → β} (hf : Function.Injective f) {d d' : FinDist α}
    (h : Eqv (d.map f) (d'.map f)) : Eqv d d' := by
  classical
  refine eqv_of_prob fun a => ?_
  rw [← prob_map_of_injective hf d a, ← prob_map_of_injective hf d' a]
  exact h.prob _

/-- Uniform distributions over lists that are permutations of each other are equivalent. -/
theorem uniform_eqv_of_perm {l l' : List α} (h : l.Perm l') : Eqv (uniform l) (uniform l') := by
  unfold uniform
  rw [h.length_eq]
  exact eqv_of_perm (h.map _)

/-! ## Probability distributions -/

theorem mass_eq_probB (d : FinDist α) : d.mass = d.probB fun _ => true := by
  simp [mass, probB]

theorem expect_const_one (d : FinDist α) : d.expect (fun _ => 1) = d.mass := by
  simp [expect, mass]

theorem expect_congr {d : FinDist α} {g g' : α → ℚ} (h : ∀ p ∈ d.outcomes, g p.2 = g' p.2) :
    d.expect g = d.expect g' := by
  unfold expect
  exact congrArg List.sum (List.map_congr_left fun p hp => by rw [h p hp])

theorem isProb_pure (a : α) : (pure a).IsProb := by
  refine ⟨fun p hp => ?_, by simp [mass, pure]⟩
  simp only [pure, List.mem_singleton] at hp
  simp [hp]

theorem isProb_uniform {l : List α} (hl : l ≠ []) : (uniform l).IsProb := by
  refine ⟨fun p hp => ?_, ?_⟩
  · simp only [uniform, List.mem_map] at hp
    obtain ⟨a, _, rfl⟩ := hp
    positivity
  · have hlen : (l.length : ℚ) ≠ 0 := by
      simpa using hl
    simp only [mass, uniform, List.map_map, Function.comp_def, List.map_const', List.sum_replicate,
      nsmul_eq_mul]
    field_simp

theorem IsProb.bind {d : FinDist α} (hd : d.IsProb) {k : α → FinDist β}
    (hk : ∀ p ∈ d.outcomes, (k p.2).IsProb) : (d.bind k).IsProb := by
  refine ⟨fun r hr => ?_, ?_⟩
  · simp only [FinDist.bind, List.mem_flatMap, List.mem_map] at hr
    obtain ⟨p, hp, r', hr', rfl⟩ := hr
    exact mul_nonneg (hd.1 p hp) ((hk p hp).1 r' hr')
  · rw [mass_eq_probB, probB_bind, expect_congr (g' := fun _ => 1), expect_const_one, hd.2]
    intro p hp
    rw [← mass_eq_probB, (hk p hp).2]

/-! ## Disjoint events -/

theorem probB_nonneg {d : FinDist α} (hd : ∀ p ∈ d.outcomes, 0 ≤ p.1) (S : α → Bool) :
    0 ≤ d.probB S := by
  unfold probB
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  exact hd p (List.mem_filter.mp hp).1

theorem probB_le_mass {d : FinDist α} (hd : ∀ p ∈ d.outcomes, 0 ≤ p.1) (S : α → Bool) :
    d.probB S ≤ d.mass := by
  obtain ⟨l⟩ := d
  induction l with
  | nil => simp [probB, mass]
  | cons p l ih =>
    have hp : 0 ≤ p.1 := hd p (by simp)
    have ih' := ih fun q hq => hd q (by simp [hq])
    rw [probB_cons]
    have hm : (⟨p :: l⟩ : FinDist α).mass = p.1 + (⟨l⟩ : FinDist α).mass := by simp [mass]
    rw [hm]
    split_ifs <;> linarith

/-- Two events that no outcome satisfies together: the weights add. -/
theorem probB_or {d : FinDist α} (S S' : α → Bool)
    (h : ∀ p ∈ d.outcomes, ¬ (S p.2 = true ∧ S' p.2 = true)) :
    d.probB (fun a => S a || S' a) = d.probB S + d.probB S' := by
  obtain ⟨l⟩ := d
  induction l with
  | nil => simp [probB_nil]
  | cons p l ih =>
    have hp := h p (by simp)
    have ih' := ih fun q hq => h q (by simp [hq])
    rw [probB_cons, probB_cons, probB_cons, ih']
    cases h1 : S p.2 <;> cases h2 : S' p.2 <;> simp_all <;> ring

/-- **Counting bound.**  The weights of pairwise disjoint events of a probability distribution
add up to at most one. -/
theorem sum_probB_le_one {d : FinDist α} (hd : d.IsProb) (l : List (α → Bool))
    (hdis : l.Pairwise fun S S' => ∀ p ∈ d.outcomes, ¬ (S p.2 = true ∧ S' p.2 = true)) :
    (l.map d.probB).sum ≤ 1 := by
  have key : (l.map d.probB).sum = d.probB fun a => l.any fun S => S a := by
    induction l with
    | nil => simp [probB]
    | cons S l ih =>
      rw [List.pairwise_cons] at hdis
      rw [List.map_cons, List.sum_cons, ih hdis.2]
      have hd' : ∀ p ∈ d.outcomes, ¬ (S p.2 = true ∧ (l.any fun S' => S' p.2) = true) := by
        rintro p hp ⟨h1, h2⟩
        obtain ⟨S', hS', hS'p⟩ := List.any_eq_true.mp h2
        exact hdis.1 S' hS' p hp ⟨h1, hS'p⟩
      rw [← probB_or S _ hd']
      simp [List.any_cons]
  rw [key, ← hd.2]
  exact probB_le_mass hd.1 _

theorem IsProb.map {d : FinDist α} (hd : d.IsProb) (f : α → β) : (d.map f).IsProb := by
  refine ⟨fun p hp => ?_, ?_⟩
  · simp only [map_outcomes, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact hd.1 q hq
  · rw [← hd.2]
    simp [mass, List.map_map, Function.comp_def]

/-! ## Calculus of expectations -/

theorem expect_pure (a : α) (g : α → ℚ) : (pure a).expect g = g a := by
  simp [expect, pure]

theorem expect_add (d : FinDist α) (g g' : α → ℚ) :
    d.expect (fun a => g a + g' a) = d.expect g + d.expect g' := by
  simp [expect, mul_add, List.sum_map_add]

theorem expect_mul_left (d : FinDist α) (c : ℚ) (g : α → ℚ) :
    d.expect (fun a => c * g a) = c * d.expect g := by
  simp only [expect, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun p _ => by ring)

/-- The expectation under `bind` is the expectation of the conditional expectations. -/
theorem expect_bind (d : FinDist α) (k : α → FinDist β) (g : β → ℚ) :
    (d.bind k).expect g = d.expect fun a => (k a).expect g := by
  obtain ⟨l⟩ := d
  induction l with
  | nil => rfl
  | cons p l ih =>
    have e : (bind ⟨p :: l⟩ k : FinDist β) =
        ⟨((k p.2).outcomes.map fun r => (p.1 * r.1, r.2)) ++ (bind ⟨l⟩ k).outcomes⟩ := by
      ext1; simp [bind]
    rw [e, expect_cons, ← ih]
    simp only [expect, List.map_append, List.sum_append, List.map_map]
    congr 1
    rw [← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun r _ => by simp only [Function.comp]; ring)

/-- A property that holds for the outcomes of `d` and is preserved by `k` holds for the outcomes
of `d.bind k`. -/
theorem forall_outcomes_bind {d : FinDist α} {k : α → FinDist β} {P : β → Prop}
    (h : ∀ p ∈ d.outcomes, ∀ r ∈ (k p.2).outcomes, P r.2) :
    ∀ r ∈ (d.bind k).outcomes, P r.2 := by
  intro r hr
  simp only [FinDist.bind, List.mem_flatMap, List.mem_map] at hr
  obtain ⟨p, hp, r', hr', rfl⟩ := hr
  exact h p hp r' hr'

theorem forall_outcomes_map {d : FinDist α} {f : α → β} {P : β → Prop}
    (h : ∀ p ∈ d.outcomes, P (f p.2)) : ∀ r ∈ (d.map f).outcomes, P r.2 := by
  intro r hr
  simp only [map_outcomes, List.mem_map] at hr
  obtain ⟨p, hp, rfl⟩ := hr
  exact h p hp

end FinDist

end Tier0
