import Tier0.FinDistLemmas

/-!
# Closeness of finite distributions

`FinDist.Close d d' ε` says that `d` and `d'` differ by at most `ε` in total variation: every
test function with values in `[0, 1]` (in particular every event) has expectations that differ
by at most `ε`.  For `ε = 0` this is `FinDist.Eqv`.  Closeness is preserved by `map`, and by
`bind` with the errors adding up, which is all the approximate invariance proofs need.
-/

namespace Tier0

namespace FinDist

variable {α β : Type*}

/-- Nonnegative weights with total weight at most one. -/
def IsSubProb (d : FinDist α) : Prop := (∀ p ∈ d.outcomes, 0 ≤ p.1) ∧ d.mass ≤ 1

theorem IsProb.isSubProb {d : FinDist α} (h : d.IsProb) : d.IsSubProb := ⟨h.1, h.2.le⟩

theorem isSubProb_nil : (⟨[]⟩ : FinDist α).IsSubProb := ⟨by simp, by simp [mass]⟩

theorem IsSubProb.map {d : FinDist α} (hd : d.IsSubProb) (f : α → β) : (d.map f).IsSubProb := by
  refine ⟨fun p hp => ?_, ?_⟩
  · simp only [map_outcomes, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact hd.1 q hq
  · have : (d.map f).mass = d.mass := by simp [mass, List.map_map, Function.comp_def]
    rw [this]; exact hd.2

/-- A test function: values in `[0, 1]`. -/
def IsTest (g : α → ℚ) : Prop := ∀ a, 0 ≤ g a ∧ g a ≤ 1

theorem mass_cons (p : ℚ × α) (l : List (ℚ × α)) :
    (⟨p :: l⟩ : FinDist α).mass = p.1 + (⟨l⟩ : FinDist α).mass := by simp [mass]

theorem expect_nonneg {d : FinDist α} (hd : ∀ p ∈ d.outcomes, 0 ≤ p.1) {g : α → ℚ}
    (hg : ∀ a, 0 ≤ g a) : 0 ≤ d.expect g := by
  unfold expect
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  exact mul_nonneg (hd p hp) (hg p.2)

theorem expect_le_mass {d : FinDist α} (hd : ∀ p ∈ d.outcomes, 0 ≤ p.1) {g : α → ℚ}
    (hg : IsTest g) : d.expect g ≤ d.mass := by
  obtain ⟨l⟩ := d
  induction l with
  | nil => simp [expect, mass]
  | cons p l ih =>
    have hp : 0 ≤ p.1 := hd p (by simp)
    have ih' := ih fun q hq => hd q (by simp [hq])
    rw [expect_cons, mass_cons]
    have := mul_le_of_le_one_right hp (hg p.2).2
    linarith

/-- For a sub-probability distribution, the expectation of a test function is a test value. -/
theorem IsSubProb.expect_mem {d : FinDist α} (hd : d.IsSubProb) {g : α → ℚ} (hg : IsTest g) :
    0 ≤ d.expect g ∧ d.expect g ≤ 1 :=
  ⟨expect_nonneg hd.1 fun a => (hg a).1, (expect_le_mass hd.1 hg).trans hd.2⟩

theorem abs_expect_sub_le {d : FinDist α} (hd : ∀ p ∈ d.outcomes, 0 ≤ p.1) {G G' : α → ℚ}
    {δ : ℚ} (h : ∀ a, |G a - G' a| ≤ δ) : |d.expect G - d.expect G'| ≤ δ * d.mass := by
  obtain ⟨l⟩ := d
  induction l with
  | nil => simp [expect, mass]
  | cons p l ih =>
    have hp : 0 ≤ p.1 := hd p (by simp)
    have ih' := ih fun q hq => hd q (by simp [hq])
    rw [expect_cons, expect_cons, mass_cons]
    have h1 : |p.1 * G p.2 - p.1 * G' p.2| ≤ δ * p.1 := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hp, mul_comm]
      exact mul_le_mul_of_nonneg_right (h p.2) hp
    have h2 : p.1 * G p.2 + (⟨l⟩ : FinDist α).expect G -
        (p.1 * G' p.2 + (⟨l⟩ : FinDist α).expect G') =
        (p.1 * G p.2 - p.1 * G' p.2) +
          ((⟨l⟩ : FinDist α).expect G - (⟨l⟩ : FinDist α).expect G') := by ring
    rw [h2]
    calc |(p.1 * G p.2 - p.1 * G' p.2) +
          ((⟨l⟩ : FinDist α).expect G - (⟨l⟩ : FinDist α).expect G')|
        ≤ |p.1 * G p.2 - p.1 * G' p.2| +
          |(⟨l⟩ : FinDist α).expect G - (⟨l⟩ : FinDist α).expect G'| := abs_add_le _ _
      _ ≤ δ * p.1 + δ * (⟨l⟩ : FinDist α).mass := add_le_add h1 ih'
      _ = δ * (p.1 + (⟨l⟩ : FinDist α).mass) := by ring

theorem probB_eq_expect (d : FinDist α) (S : α → Bool) :
    d.probB S = d.expect fun a => if S a then 1 else 0 := by
  obtain ⟨l⟩ := d
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [probB_cons, expect_cons, ih]
    by_cases h : S p.2 <;> simp [h]

theorem expect_map' (d : FinDist α) (f : α → β) (g : β → ℚ) :
    (d.map f).expect g = d.expect (g ∘ f) := by
  simp [expect, List.map_map, Function.comp_def]

/-! ## Closeness -/

/-- `d` and `d'` differ by at most `ε` in total variation. -/
def Close (d d' : FinDist α) (ε : ℚ) : Prop :=
  ∀ g : α → ℚ, IsTest g → |d.expect g - d'.expect g| ≤ ε

namespace Close

theorem of_eqv {d d' : FinDist α} (h : Eqv d d') : Close d d' 0 := fun g _ => by
  rw [h.expect g, sub_self, abs_zero]

theorem refl (d : FinDist α) : Close d d 0 := of_eqv (Eqv.refl d)

theorem mono {d d' : FinDist α} {ε ε' : ℚ} (h : Close d d' ε) (hε : ε ≤ ε') : Close d d' ε' :=
  fun g hg => (h g hg).trans hε

theorem symm {d d' : FinDist α} {ε : ℚ} (h : Close d d' ε) : Close d' d ε := fun g hg => by
  rw [abs_sub_comm]; exact h g hg

theorem trans {d d' d'' : FinDist α} {ε δ : ℚ} (h : Close d d' ε) (h' : Close d' d'' δ) :
    Close d d'' (ε + δ) := fun g hg => by
  have := abs_sub_le (d.expect g) (d'.expect g) (d''.expect g)
  linarith [h g hg, h' g hg]

theorem map {d d' : FinDist α} {ε : ℚ} (h : Close d d' ε) (f : α → β) :
    Close (d.map f) (d'.map f) ε := fun g hg => by
  rw [expect_map', expect_map']
  exact h _ fun a => hg (f a)

/-- Events have probabilities within `ε`. -/
theorem probB {d d' : FinDist α} {ε : ℚ} (h : Close d d' ε) (S : α → Bool) :
    |d.probB S - d'.probB S| ≤ ε := by
  rw [probB_eq_expect, probB_eq_expect]
  exact h _ fun a => by by_cases hS : S a <;> simp [hS]

/-- Closeness is preserved by `bind` with a common sub-probability kernel. -/
theorem bind_left {d d' : FinDist α} {ε : ℚ} (h : Close d d' ε) {k : α → FinDist β}
    (hk : ∀ a, (k a).IsSubProb) : Close (d.bind k) (d'.bind k) ε := fun g hg => by
  rw [expect_bind, expect_bind]
  exact h _ fun a => (hk a).expect_mem hg

/-- Kernels that are `δ`-close give `δ`-close results. -/
theorem bind_right {d : FinDist α} (hd : d.IsSubProb) {k k' : α → FinDist β} {δ : ℚ}
    (hδ : 0 ≤ δ) (hk : ∀ a, Close (k a) (k' a) δ) : Close (d.bind k) (d.bind k') δ :=
  fun g hg => by
    rw [expect_bind, expect_bind]
    have h1 := abs_expect_sub_le hd.1 (G := fun a => (k a).expect g)
      (G' := fun a => (k' a).expect g) (δ := δ) fun a => hk a g hg
    exact h1.trans (mul_le_of_le_one_right hδ hd.2)

/-- Closeness can be tested after tagging outcomes with `some`. -/
theorem of_map_some {d d' : FinDist α} {ε : ℚ} (h : Close (d.map some) (d'.map some) ε) :
    Close d d' ε := fun g hg => by
  have := h (fun o => match o with | some a => g a | none => 0) fun o => by
    cases o with
    | none => simp
    | some a => exact hg a
  rwa [expect_map', expect_map'] at this

end Close

end FinDist

end Tier0
