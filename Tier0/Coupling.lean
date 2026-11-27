import Tier0.Approx

/-!
# A coupling of two prior samples

For a permutation `σ` of the worlds that does not preserve the prior `P₀`, a sample `ω` from
`P₀` and its image `σ⁻¹ ω` do not have the same law.  This file constructs a *coupling*: a joint
law of two worlds `(ω, ω')`, each of which is distributed according to `P₀`, such that
`ω' = σ⁻¹ ω` except with probability `priorShift σ`, the total variation distance between `P₀`
and `P₀ ∘ σ`.  This is the usual maximal coupling of two laws, written out as a weighted list.

* `FinDist.iid_map`, `FinDist.iid_congr`, `FinDist.iid_probB_any_le` — three facts about `n`
  independent draws: mapping commutes with drawing, equivalent laws give equivalent samples, and
  the union bound.
* `World.maxCoupling` — the coupling.  With `c ω = min (P₀ ω) (P₀ (σ⁻¹ ω))` (the *overlap*), it
  puts weight `c ω` on the matched pair `(ω, σ⁻¹ ω)` and distributes the remaining weight
  `R = 1 − ∑ c` as the product of the two residual laws `(P₀ ω − c ω) / R` and
  `(P₀ ω' − c (σ ω')) / R`.  If `R = 0` the second part vanishes (`x / 0 = 0`), and so do the
  residuals.
* `World.maxCoupling_isProb`, `World.maxCoupling_fst`, `World.maxCoupling_snd` — it is a
  probability distribution, and both marginals are the prior sample.
* `World.maxCoupling_mismatch` — the two samples fail to correspond with probability at most
  `priorShift σ`.
-/

namespace Tier0

namespace FinDist

variable {α β : Type*}

/-! ## Independent draws -/

/-- Mapping each of `n` independent draws is `n` independent draws from the mapped law. -/
theorem iid_map (ρ : FinDist α) (f : α → β) (n : ℕ) :
    (iid ρ n).map (List.map f) = iid (ρ.map f) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iid, map_bind, map_map, bind_map]
    rw [← ih]
    simp only [map_map]
    rfl

/-- Independent draws from equivalent laws are equivalent. -/
theorem iid_congr {ρ ρ' : FinDist α} (h : Eqv ρ ρ') (n : ℕ) : Eqv (iid ρ n) (iid ρ' n) := by
  induction n with
  | zero => exact Eqv.refl _
  | succ n ih => exact h.bind fun _ => ih.map _

/-- Expectations are monotone for nonnegative weights. -/
private theorem expect_mono_aux {d : FinDist α} (hd : ∀ p ∈ d.outcomes, 0 ≤ p.1) {g g' : α → ℚ}
    (h : ∀ a, g a ≤ g' a) : d.expect g ≤ d.expect g' := by
  unfold expect
  refine List.sum_le_sum fun p hp => ?_
  exact mul_le_mul_of_nonneg_left (h p.2) (hd p hp)

/-- The expectation of a constant under a probability distribution. -/
private theorem expect_const_aux {d : FinDist α} (hd : d.IsProb) (c : ℚ) :
    d.expect (fun _ => c) = c := by
  have h := expect_mul_left d c fun _ => 1
  rw [expect_const_one, hd.2] at h
  simpa using h

/-- Union bound: the probability that some of `n` independent draws is bad is at most `n` times
the probability that one draw is bad. -/
theorem iid_probB_any_le {ρ : FinDist α} (hρ : ρ.IsProb) (bad : α → Bool) (n : ℕ) :
    (iid ρ n).probB (fun l => l.any bad) ≤ n * ρ.probB bad := by
  induction n with
  | zero => simp [iid, pure, probB]
  | succ n ih =>
    have hn := iid_isProb hρ n
    have e : (iid ρ (n + 1)).probB (fun l => l.any bad) =
        ρ.expect fun a => (iid ρ n).probB fun l => bad a || l.any bad := by
      simp only [iid, probB_bind, probB_map]
      rfl
    have hle : ∀ a, (iid ρ n).probB (fun l => bad a || l.any bad) ≤
        (if bad a then 1 else 0) + (iid ρ n).probB (fun l => l.any bad) := by
      intro a
      cases h : bad a
      · simp
      · simp only [Bool.true_or, ↓reduceIte]
        rw [← mass_eq_probB, hn.2]
        linarith [probB_nonneg hn.1 fun l => l.any bad]
    rw [e]
    calc ρ.expect (fun a => (iid ρ n).probB fun l => bad a || l.any bad)
        ≤ ρ.expect fun a => (if bad a then 1 else 0) + (iid ρ n).probB (fun l => l.any bad) :=
          expect_mono_aux hρ.1 hle
      _ = ρ.probB bad + (iid ρ n).probB (fun l => l.any bad) := by
          rw [expect_add, ← probB_eq_expect, expect_const_aux hρ]
      _ ≤ ((n + 1 : ℕ) : ℚ) * ρ.probB bad := by
          push_cast
          linarith

/-! ## Weights of events for distributions given as explicit lists -/

private theorem probB_mk_map {ι : Type*} (l : List ι) (w : ι → ℚ) (f : ι → α) (S : α → Bool) :
    (⟨l.map fun x => (w x, f x)⟩ : FinDist α).probB S =
      (l.map fun x => if S (f x) then w x else 0).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, probB_cons, ih, List.map_cons, List.sum_cons]

private theorem probB_mk_flatMap {ι : Type*} (l : List ι) (g : ι → List (ℚ × α))
    (S : α → Bool) :
    (⟨l.flatMap g⟩ : FinDist α).probB S =
      (l.map fun x => (⟨g x⟩ : FinDist α).probB S).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, probB_append, ih, List.map_cons, List.sum_cons]

end FinDist

/-- A sum over a duplicate-free list of all elements is the sum over the type. -/
private theorem list_sum_eq_sum {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {worlds : List Ω}
    (hnd : worlds.Nodup) (hall : ∀ ω, ω ∈ worlds) (f : Ω → ℚ) :
    (worlds.map f).sum = ∑ ω, f ω := by
  have hfin : worlds.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr fun ω =>
    List.mem_toFinset.mpr (hall ω)
  rw [← hfin, List.sum_toFinset _ hnd]

/-- If nonnegative numbers `a j` add up to `R`, then `a i * R / R = a i`, also for `R = 0`. -/
private theorem mul_div_cancel_of_sum {ι : Type*} [Fintype ι] {a : ι → ℚ} {R : ℚ}
    (ha : ∀ i, 0 ≤ a i) (hR : ∑ j, a j = R) (i : ι) : a i * R / R = a i := by
  by_cases h : R = 0
  · have h0 : a i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => ha j).mp (hR.trans h) i (Finset.mem_univ i)
    rw [h0, zero_mul, zero_div]
  · exact mul_div_cancel_right₀ _ h

section

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {V : Type*} (𝔚 : World Ω V)

/-! ## The overlap of the prior with its image under `σ` -/

/-- The overlap of `P₀` and its image under `σ` at `ω`: the smaller of `P₀ ω` and
`P₀ (σ⁻¹ ω)`. -/
def World.overlap (σ : Equiv.Perm Ω) (ω : Ω) : ℚ :=
  min (𝔚.prior.mass ω) (𝔚.prior.mass (σ⁻¹ ω))

omit [DecidableEq Ω] in
theorem World.overlap_nonneg (σ : Equiv.Perm Ω) (ω : Ω) : 0 ≤ 𝔚.overlap σ ω :=
  le_min (𝔚.prior.mass_nonneg _) (𝔚.prior.mass_nonneg _)

omit [DecidableEq Ω] in
theorem World.overlap_le (σ : Equiv.Perm Ω) (ω : Ω) : 𝔚.overlap σ ω ≤ 𝔚.prior.mass ω :=
  min_le_left _ _

omit [DecidableEq Ω] in
theorem World.overlap_apply (σ : Equiv.Perm Ω) (ω : Ω) :
    𝔚.overlap σ (σ ω) = min (𝔚.prior.mass (σ ω)) (𝔚.prior.mass ω) := by
  simp [World.overlap]

omit [DecidableEq Ω] in
theorem World.overlap_apply_le (σ : Equiv.Perm Ω) (ω : Ω) :
    𝔚.overlap σ (σ ω) ≤ 𝔚.prior.mass ω := by
  rw [𝔚.overlap_apply]
  exact min_le_right _ _

omit [DecidableEq Ω] in
/-- The first residual weights add up to the total residual weight. -/
theorem World.sum_residual_fst (σ : Equiv.Perm Ω) :
    ∑ ω, (𝔚.prior.mass ω - 𝔚.overlap σ ω) = 1 - ∑ ω, 𝔚.overlap σ ω := by
  rw [Finset.sum_sub_distrib, 𝔚.prior.mass_sum]

omit [DecidableEq Ω] in
/-- The second residual weights add up to the total residual weight. -/
theorem World.sum_residual_snd (σ : Equiv.Perm Ω) :
    ∑ ω, (𝔚.prior.mass ω - 𝔚.overlap σ (σ ω)) = 1 - ∑ ω, 𝔚.overlap σ ω := by
  rw [Finset.sum_sub_distrib, 𝔚.prior.mass_sum, Equiv.sum_comp σ (𝔚.overlap σ)]

omit [DecidableEq Ω] in
theorem World.residual_nonneg (σ : Equiv.Perm Ω) : 0 ≤ 1 - ∑ ω, 𝔚.overlap σ ω := by
  rw [← 𝔚.sum_residual_fst σ]
  exact Finset.sum_nonneg fun ω _ => sub_nonneg.mpr (𝔚.overlap_le σ ω)

omit [DecidableEq Ω] in
/-- **The total residual weight is the prior shift.** -/
theorem World.one_sub_sum_overlap (σ : Equiv.Perm Ω) :
    1 - ∑ ω, 𝔚.overlap σ ω = 𝔚.priorShift σ := by
  have h : ∀ ω, 𝔚.overlap σ (σ ω) =
      (𝔚.prior.mass (σ ω) + 𝔚.prior.mass ω - |𝔚.prior.mass (σ ω) - 𝔚.prior.mass ω|) / 2 := by
    intro ω
    rw [𝔚.overlap_apply]
    rcases le_total (𝔚.prior.mass (σ ω)) (𝔚.prior.mass ω) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  rw [← Equiv.sum_comp σ (𝔚.overlap σ)]
  simp only [h]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Equiv.sum_comp σ 𝔚.prior.mass, 𝔚.prior.mass_sum, World.priorShift]
  ring

omit [DecidableEq Ω] in
/-- Summing the product weights over the second world gives the first residual weight. -/
theorem World.sum_residual_mul_snd (σ : Equiv.Perm Ω) (ω : Ω) :
    ∑ ω', (𝔚.prior.mass ω - 𝔚.overlap σ ω) * (𝔚.prior.mass ω' - 𝔚.overlap σ (σ ω')) /
        (1 - ∑ ω, 𝔚.overlap σ ω) = 𝔚.prior.mass ω - 𝔚.overlap σ ω := by
  rw [← Finset.sum_div, ← Finset.mul_sum, 𝔚.sum_residual_snd]
  exact mul_div_cancel_of_sum (fun ω => sub_nonneg.mpr (𝔚.overlap_le σ ω))
    (𝔚.sum_residual_fst σ) ω

omit [DecidableEq Ω] in
/-- Summing the product weights over the first world gives the second residual weight. -/
theorem World.sum_residual_mul_fst (σ : Equiv.Perm Ω) (ω' : Ω) :
    ∑ ω, (𝔚.prior.mass ω - 𝔚.overlap σ ω) * (𝔚.prior.mass ω' - 𝔚.overlap σ (σ ω')) /
        (1 - ∑ ω, 𝔚.overlap σ ω) = 𝔚.prior.mass ω' - 𝔚.overlap σ (σ ω') := by
  rw [← Finset.sum_div, ← Finset.sum_mul, 𝔚.sum_residual_fst, mul_comm]
  exact mul_div_cancel_of_sum (fun ω => sub_nonneg.mpr (𝔚.overlap_apply_le σ ω))
    (𝔚.sum_residual_snd σ) ω'

/-! ## The coupling -/

/-- A coupling of two prior samples under which the second is the `σ⁻¹`-image of the first as
often as possible.  The first part of the list carries the overlap on the matched pairs
`(ω, σ⁻¹ ω)`; the second part is the product of the two residual laws.  `worlds` is an explicit
list of the sample space. -/
def World.maxCoupling (σ : Equiv.Perm Ω) (worlds : List Ω) : FinDist (Ω × Ω) :=
  ⟨(worlds.map fun ω => (𝔚.overlap σ ω, (ω, σ⁻¹ ω))) ++
    worlds.flatMap fun ω => worlds.map fun ω' =>
      ((𝔚.prior.mass ω - 𝔚.overlap σ ω) * (𝔚.prior.mass ω' - 𝔚.overlap σ (σ ω')) /
        (1 - (worlds.map (𝔚.overlap σ)).sum), (ω, ω'))⟩

variable {worlds : List Ω} (hnd : worlds.Nodup) (hall : ∀ ω, ω ∈ worlds)

include hnd hall

/-- The weight the coupling gives to an event, as sums over the worlds. -/
theorem World.maxCoupling_probB (σ : Equiv.Perm Ω) (T : Ω × Ω → Bool) :
    (𝔚.maxCoupling σ worlds).probB T =
      ∑ ω, (if T (ω, σ⁻¹ ω) then 𝔚.overlap σ ω else 0) +
      ∑ ω, ∑ ω', if T (ω, ω') then
        (𝔚.prior.mass ω - 𝔚.overlap σ ω) * (𝔚.prior.mass ω' - 𝔚.overlap σ (σ ω')) /
          (1 - ∑ ω, 𝔚.overlap σ ω) else 0 := by
  have hR : (worlds.map (𝔚.overlap σ)).sum = ∑ ω, 𝔚.overlap σ ω := list_sum_eq_sum hnd hall _
  unfold World.maxCoupling
  rw [hR, FinDist.probB_append, FinDist.probB_mk_map, FinDist.probB_mk_flatMap,
    list_sum_eq_sum hnd hall, list_sum_eq_sum hnd hall]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [FinDist.probB_mk_map, list_sum_eq_sum hnd hall]

/-- The weight the prior sample gives to an event, as a sum over the worlds. -/
theorem priorSampler_probB (S : Ω → Bool) :
    (priorSampler 𝔚 worlds).probB S = ∑ ω, if S ω then 𝔚.prior.mass ω else 0 := by
  unfold priorSampler
  rw [FinDist.probB_mk_map, list_sum_eq_sum hnd hall]

/-- The first marginal of the coupling is the prior sample. -/
theorem World.maxCoupling_fst (σ : Equiv.Perm Ω) :
    FinDist.Eqv ((𝔚.maxCoupling σ worlds).map Prod.fst) (priorSampler 𝔚 worlds) := by
  intro S
  rw [FinDist.probB_map, 𝔚.maxCoupling_probB hnd hall, priorSampler_probB 𝔚 hnd hall,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [Function.comp]
  by_cases hS : S ω = true
  · simp only [hS, ↓reduceIte]
    rw [𝔚.sum_residual_mul_snd σ ω]
    ring
  · simp [hS]

/-- The second marginal of the coupling is the prior sample. -/
theorem World.maxCoupling_snd (σ : Equiv.Perm Ω) :
    FinDist.Eqv ((𝔚.maxCoupling σ worlds).map Prod.snd) (priorSampler 𝔚 worlds) := by
  intro S
  rw [FinDist.probB_map, 𝔚.maxCoupling_probB hnd hall, priorSampler_probB 𝔚 hnd hall,
    Finset.sum_comm,
    ← Equiv.sum_comp σ fun ω => if (S ∘ Prod.snd) (ω, σ⁻¹ ω) then 𝔚.overlap σ ω else 0,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  have e : σ⁻¹ (σ ω') = ω' := by simp
  simp only [Function.comp, e]
  by_cases hS : S ω' = true
  · simp only [hS, ↓reduceIte]
    rw [𝔚.sum_residual_mul_fst σ ω']
    ring
  · simp [hS]

/-- The coupling is a probability distribution. -/
theorem World.maxCoupling_isProb (σ : Equiv.Perm Ω) : (𝔚.maxCoupling σ worlds).IsProb := by
  refine ⟨fun q hq => ?_, ?_⟩
  · unfold World.maxCoupling at hq
    simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hq
    rcases hq with ⟨ω, _, rfl⟩ | ⟨ω, _, ω', _, rfl⟩
    · exact 𝔚.overlap_nonneg σ ω
    · rw [list_sum_eq_sum hnd hall]
      exact div_nonneg
        (mul_nonneg (sub_nonneg.mpr (𝔚.overlap_le σ ω)) (sub_nonneg.mpr (𝔚.overlap_apply_le σ ω')))
        (𝔚.residual_nonneg σ)
  · have h := 𝔚.maxCoupling_fst hnd hall σ fun _ => true
    rw [FinDist.probB_map] at h
    rw [FinDist.mass_eq_probB]
    exact h.trans ((FinDist.mass_eq_probB _).symm.trans (priorSampler_isProb 𝔚 hnd hall).2)

/-- The two samples fail to correspond with probability at most the prior shift of `σ`. -/
theorem World.maxCoupling_mismatch (σ : Equiv.Perm Ω) :
    (𝔚.maxCoupling σ worlds).probB (fun p => decide (p.2 ≠ σ⁻¹ p.1)) ≤ 𝔚.priorShift σ := by
  rw [𝔚.maxCoupling_probB hnd hall]
  have h1 : ∑ ω, (if (fun p : Ω × Ω => decide (p.2 ≠ σ⁻¹ p.1)) (ω, σ⁻¹ ω) = true
      then 𝔚.overlap σ ω else 0) = 0 := by simp
  have h2 : ∀ ω, (∑ ω', if (fun p : Ω × Ω => decide (p.2 ≠ σ⁻¹ p.1)) (ω, ω') = true then
      (𝔚.prior.mass ω - 𝔚.overlap σ ω) * (𝔚.prior.mass ω' - 𝔚.overlap σ (σ ω')) /
        (1 - ∑ ω, 𝔚.overlap σ ω) else 0) ≤ 𝔚.prior.mass ω - 𝔚.overlap σ ω := by
    intro ω
    refine le_of_le_of_eq (Finset.sum_le_sum fun ω' _ => ?_) (𝔚.sum_residual_mul_snd σ ω)
    have h0 : 0 ≤ (𝔚.prior.mass ω - 𝔚.overlap σ ω) *
        (𝔚.prior.mass ω' - 𝔚.overlap σ (σ ω')) / (1 - ∑ ω, 𝔚.overlap σ ω) :=
      div_nonneg
        (mul_nonneg (sub_nonneg.mpr (𝔚.overlap_le σ ω)) (sub_nonneg.mpr (𝔚.overlap_apply_le σ ω')))
        (𝔚.residual_nonneg σ)
    split_ifs
    · exact le_refl _
    · exact h0
  rw [h1, zero_add]
  exact le_of_le_of_eq (Finset.sum_le_sum fun ω _ => h2 ω)
    ((𝔚.sum_residual_fst σ).trans (𝔚.one_sub_sum_overlap σ))

end

end Tier0
