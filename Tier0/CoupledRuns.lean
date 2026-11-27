import Tier0.Ratio

/-!
# Two runs driven by coupled samples

`Tier0/Approx.lean` bounds how far the *laws* of a trainer and of its relabelled copy are apart
in total variation; that bound grows with the number of steps.  This file prepares a bound that
does not grow: on how far the *weights* of two suitably coupled runs are apart, on average.

* `coupledLaw θ₀ γ upd t` — the joint law of two runs of a sample-based trainer after `t`
  steps, both started at `θ₀`, where at each step the pair of samples is drawn from `γ`.
* `coupledLaw_fst`, `coupledLaw_snd` — if both marginals of `γ` are the sampler's law, each of
  the two runs has the law of the trainer.
* `coupledLaw_expect_le` — **contraction lemma**: if one coupled step maps the expected distance
  `d` to at most `a·d + b`, and `a·B + b ≤ B`, then the expected distance is at most `B` at
  every step.
* `Weights.l1` — the `L¹` distance of two weight vectors; `batchStep_l1_same` (a step with the
  same batch contracts it by `1 − κ`), `batchStep_l1_move` (a step moves a weight vector by at
  most `2κ`).
* `batchStep_coupled_le` — one coupled step of the simulation-based trainer: if the second batch
  is the `σ⁻¹`-image of the first, the distance between the relabelled first run and the second
  run contracts (by `1 − κ` when the batch contains a consistent world); otherwise it grows by at
  most `2κ`.
* `sgd_coupled_bound` — hence, for *any* coupling `γ` of the batches, the expected distance is at
  most `2 · P(batches do not correspond) / P(they correspond and contain a consistent world)` at
  every step.

`Tier0/CoupledSGD.lean` supplies the coupling and the final statement.
-/

open scoped Pointwise

namespace Tier0

open FinDist

/-! ## Expectations: monotonicity and affine functions -/

namespace FinDist

variable {α : Type*}

theorem expect_mono {d : FinDist α} (hd : ∀ p ∈ d.outcomes, 0 ≤ p.1) {g g' : α → ℚ}
    (h : ∀ p ∈ d.outcomes, g p.2 ≤ g' p.2) : d.expect g ≤ d.expect g' := by
  unfold expect
  exact List.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (h p hp) (hd p hp)

theorem expect_affine (d : FinDist α) (a b : ℚ) (g : α → ℚ) :
    d.expect (fun x => a * g x + b) = a * d.expect g + b * d.mass := by
  have e : (fun _ : α => b) = fun _ => b * 1 := by funext; ring
  rw [expect_add, expect_mul_left, e, expect_mul_left, expect_const_one]

end FinDist

/-! ## The coupled process -/

section Abstract

variable {Θ S : Type*}

/-- The joint law of two runs after `t` steps, both started at `θ₀`, driven by pairs of samples
drawn from `γ`. -/
def coupledLaw (θ₀ : Θ) (γ : FinDist (S × S)) (upd : S → Θ → Θ) : ℕ → FinDist (Θ × Θ)
  | 0 => pure (θ₀, θ₀)
  | t + 1 => (coupledLaw θ₀ γ upd t).bind fun p => γ.map fun s => (upd s.1 p.1, upd s.2 p.2)

theorem coupledLaw_isProb (θ₀ : Θ) {γ : FinDist (S × S)} (hγ : γ.IsProb) (upd : S → Θ → Θ)
    (t : ℕ) : (coupledLaw θ₀ γ upd t).IsProb := by
  induction t with
  | zero => exact isProb_pure _
  | succ t ih => exact ih.bind fun _ _ => hγ.map _

/-- A relation that holds at the start and is preserved by every coupled step holds for every
pair of parameters the coupled process can reach. -/
theorem coupledLaw_forall (θ₀ : Θ) (γ : FinDist (S × S)) (upd : S → Θ → Θ)
    (Inv : Θ → Θ → Prop) (h0 : Inv θ₀ θ₀)
    (hstep : ∀ θ θ', Inv θ θ' → ∀ s s', Inv (upd s θ) (upd s' θ')) (t : ℕ) :
    ∀ p ∈ (coupledLaw θ₀ γ upd t).outcomes, Inv p.2.1 p.2.2 := by
  induction t with
  | zero =>
    intro p hp
    simp only [coupledLaw, FinDist.pure, List.mem_singleton] at hp
    rw [hp]
    exact h0
  | succ t ih =>
    exact forall_outcomes_bind (P := fun q : Θ × Θ => Inv q.1 q.2) fun p hp =>
      forall_outcomes_map (P := fun q : Θ × Θ => Inv q.1 q.2) fun s _ =>
        hstep p.2.1 p.2.2 (ih p hp) s.2.1 s.2.2

variable {Ω : Type*} [DecidableEq Ω] {𝔔 : QueryFamily Ω}

/-- If the first marginal of `γ` is the sampler's law, the first run has the law of the
trainer. -/
theorem coupledLaw_fst (θ₀ : Θ) {γ : FinDist (S × S)} {ρ : FinDist S}
    (hγ : Eqv (γ.map Prod.fst) ρ) (upd : S → Θ → Θ) (readout : Θ → Predictor 𝔔) (t : ℕ) :
    Eqv ((coupledLaw θ₀ γ upd t).map Prod.fst)
      ((Trainer.ofSampler (FinDist.pure θ₀) ρ upd readout).paramLaw t) := by
  induction t with
  | zero => exact Eqv.of_eq rfl
  | succ t ih =>
    have e : (coupledLaw θ₀ γ upd (t + 1)).map Prod.fst =
        ((coupledLaw θ₀ γ upd t).map Prod.fst).bind fun θ =>
          (γ.map Prod.fst).map fun s => upd s θ := by
      simp only [coupledLaw, map_bind, map_map, bind_map]
      rfl
    rw [e]
    exact ih.bind fun θ => hγ.map _

/-- Likewise for the second run. -/
theorem coupledLaw_snd (θ₀ : Θ) {γ : FinDist (S × S)} {ρ : FinDist S}
    (hγ : Eqv (γ.map Prod.snd) ρ) (upd : S → Θ → Θ) (readout : Θ → Predictor 𝔔) (t : ℕ) :
    Eqv ((coupledLaw θ₀ γ upd t).map Prod.snd)
      ((Trainer.ofSampler (FinDist.pure θ₀) ρ upd readout).paramLaw t) := by
  induction t with
  | zero => exact Eqv.of_eq rfl
  | succ t ih =>
    have e : (coupledLaw θ₀ γ upd (t + 1)).map Prod.snd =
        ((coupledLaw θ₀ γ upd t).map Prod.snd).bind fun θ =>
          (γ.map Prod.snd).map fun s => upd s θ := by
      simp only [coupledLaw, map_bind, map_map, bind_map]
      rfl
    rw [e]
    exact ih.bind fun θ => hγ.map _

omit [DecidableEq Ω] in
/-- **Contraction lemma.**  Let `dist` be any function of two parameters.  If, for every pair
the coupled process can reach, one coupled step maps `dist` in expectation to at most
`a · dist + b`, and `B` satisfies `dist θ₀ θ₀ ≤ B` and `a · B + b ≤ B`, then the expected
distance of the two runs is at most `B` at every step. -/
theorem coupledLaw_expect_le (θ₀ : Θ) {γ : FinDist (S × S)} (hγ : γ.IsProb) (upd : S → Θ → Θ)
    (dist : Θ → Θ → ℚ) (Inv : Θ → Θ → Prop) (h0 : Inv θ₀ θ₀)
    (hInv : ∀ θ θ', Inv θ θ' → ∀ s s', Inv (upd s θ) (upd s' θ')) {a b B : ℚ} (ha : 0 ≤ a)
    (hstep : ∀ θ θ', Inv θ θ' →
      γ.expect (fun s => dist (upd s.1 θ) (upd s.2 θ')) ≤ a * dist θ θ' + b)
    (hB0 : dist θ₀ θ₀ ≤ B) (hB : a * B + b ≤ B) (t : ℕ) :
    (coupledLaw θ₀ γ upd t).expect (fun p => dist p.1 p.2) ≤ B := by
  induction t with
  | zero =>
    show (FinDist.pure (θ₀, θ₀)).expect (fun p => dist p.1 p.2) ≤ B
    rw [expect_pure]
    exact hB0
  | succ t ih =>
    have hprob := coupledLaw_isProb θ₀ hγ upd t
    have e : (coupledLaw θ₀ γ upd (t + 1)).expect (fun p => dist p.1 p.2) =
        (coupledLaw θ₀ γ upd t).expect fun p =>
          γ.expect fun s => dist (upd s.1 p.1) (upd s.2 p.2) := by
      simp only [coupledLaw]
      rw [expect_bind]
      refine congrArg _ (funext fun p => ?_)
      rw [expect_map']
      rfl
    rw [e]
    calc (coupledLaw θ₀ γ upd t).expect (fun p =>
          γ.expect fun s => dist (upd s.1 p.1) (upd s.2 p.2))
        ≤ (coupledLaw θ₀ γ upd t).expect (fun p => a * dist p.1 p.2 + b) :=
          expect_mono hprob.1 fun p hp =>
            hstep p.2.1 p.2.2 (coupledLaw_forall θ₀ γ upd Inv h0 hInv t p hp)
      _ = a * (coupledLaw θ₀ γ upd t).expect (fun p => dist p.1 p.2) + b := by
          rw [expect_affine, hprob.2, mul_one]
      _ ≤ a * B + b := by nlinarith [ih]
      _ ≤ B := hB

end Abstract

/-! ## The `L¹` distance of weight vectors -/

section L1

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The `L¹` distance of two weight vectors. -/
def Weights.l1 (w w' : Weights Ω) : ℚ := ∑ ω, |w ω - w' ω|

omit [DecidableEq Ω] in
theorem Weights.l1_nonneg (w w' : Weights Ω) : 0 ≤ w.l1 w' :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

omit [DecidableEq Ω] in
theorem Weights.l1_self (w : Weights Ω) : w.l1 w = 0 := by simp [Weights.l1]

omit [DecidableEq Ω] in
theorem Weights.l1_comm (w w' : Weights Ω) : w.l1 w' = w'.l1 w :=
  Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _

omit [DecidableEq Ω] in
theorem Weights.l1_triangle (u v w : Weights Ω) : u.l1 w ≤ u.l1 v + v.l1 w := by
  unfold Weights.l1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun ω _ => abs_sub_le _ _ _

omit [DecidableEq Ω] in
/-- Relabelling both weight vectors does not change their distance. -/
theorem Weights.l1_shuffle (σ : Equiv.Perm Ω) (u v : Weights Ω) :
    (u.shuffle σ).l1 (v.shuffle σ) = u.l1 v :=
  Equiv.sum_comp σ fun ω => |u ω - v ω|

/-- Nonnegative weights with total at most one. -/
def Weights.SubProb (w : Weights Ω) : Prop := (∀ ω, 0 ≤ w ω) ∧ ∑ ω, w ω ≤ 1

omit [DecidableEq Ω] in
theorem Weights.SubProb.shuffle {w : Weights Ω} (h : w.SubProb) (σ : Equiv.Perm Ω) :
    (w.shuffle σ).SubProb :=
  ⟨fun ω => h.1 (σ ω), by
    have : ∑ ω, w.shuffle σ ω = ∑ ω, w ω := Equiv.sum_comp σ w
    rw [this]; exact h.2⟩

theorem uniformOn_subProb (D : Finset Ω) : (Weights.uniformOn D).SubProb := by
  refine ⟨fun ω => ?_, ?_⟩
  · unfold Weights.uniformOn; split_ifs <;> positivity
  · unfold Weights.uniformOn
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos D.card with h | h
    · simp [h]
    · have : (D.card : ℚ) ≠ 0 := by exact_mod_cast h.ne'
      rw [mul_one_div, div_self this]

/-- The counts of the elements of a list add up to its length. -/
theorem sum_count (l : List Ω) : ∑ ω, (l.count ω : ℚ) = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have e : ∀ ω, (((a :: l).count ω : ℕ) : ℚ) = (l.count ω : ℚ) + if ω = a then 1 else 0 := by
      intro ω
      by_cases h : ω = a
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [Finset.sum_congr rfl fun ω _ => e ω, Finset.sum_add_distrib, ih]
    simp

/-- The empirical distribution of a batch with a consistent sample has total weight one. -/
theorem empirical_sum {D : Finset Ω} {batch : List Ω} (h : consistent D batch ≠ []) :
    ∑ ω, empirical D batch ω = 1 := by
  unfold empirical
  rw [← Finset.sum_div, sum_count]
  have : ((consistent D batch).length : ℚ) ≠ 0 := by
    exact_mod_cast (List.length_pos_iff.mpr h).ne'
  exact div_self this

/-- The minibatch step keeps nonnegative weights with total at most one (`0 ≤ κ ≤ 1`). -/
theorem batchStep_subProb (D : Finset Ω) {κ : ℚ} (hκ : 0 ≤ κ ∧ κ ≤ 1) (batch : List Ω)
    {w : Weights Ω} (hw : w.SubProb) : (batchStep D κ batch w).SubProb := by
  unfold batchStep
  split_ifs with h
  · exact hw
  · have e : ∀ ω, w ω - κ * (w ω - empirical D batch ω) =
        (1 - κ) * w ω + κ * empirical D batch ω := fun ω => by ring
    refine ⟨fun ω => ?_, ?_⟩
    · show 0 ≤ w ω - κ * (w ω - empirical D batch ω)
      rw [e]
      exact add_nonneg (mul_nonneg (by linarith [hκ.2]) (hw.1 ω))
        (mul_nonneg hκ.1 (empirical_nonneg D batch ω))
    · show ∑ ω, (w ω - κ * (w ω - empirical D batch ω)) ≤ 1
      rw [Finset.sum_congr rfl fun ω _ => e ω, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, empirical_sum h]
      nlinarith [hw.2, hκ.1, hκ.2]

/-- **A step with the same batch contracts the distance** by the factor `1 − κ`, unless the
batch has no consistent sample, in which case nothing changes. -/
theorem batchStep_l1_same (D : Finset Ω) {κ : ℚ} (hκ : 0 ≤ κ ∧ κ ≤ 1) (batch : List Ω)
    (u v : Weights Ω) :
    (batchStep D κ batch u).l1 (batchStep D κ batch v) =
      (if consistent D batch = [] then 1 else 1 - κ) * u.l1 v := by
  unfold batchStep
  split_ifs with h
  · rw [one_mul]
  · unfold Weights.l1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have : u ω - κ * (u ω - empirical D batch ω) - (v ω - κ * (v ω - empirical D batch ω)) =
        (1 - κ) * (u ω - v ω) := by ring
    rw [this, abs_mul, abs_of_nonneg (by linarith [hκ.2] : (0 : ℚ) ≤ 1 - κ)]

/-- **A step moves a weight vector by at most `2κ`.** -/
theorem batchStep_l1_move (D : Finset Ω) {κ : ℚ} (hκ : 0 ≤ κ) (batch : List Ω) {w : Weights Ω}
    (hw : w.SubProb) : (batchStep D κ batch w).l1 w ≤ 2 * κ := by
  unfold batchStep
  split_ifs with h
  · rw [Weights.l1_self]; linarith
  · unfold Weights.l1
    have e : ∀ ω, |w ω - κ * (w ω - empirical D batch ω) - w ω| ≤
        κ * (empirical D batch ω + w ω) := by
      intro ω
      have : w ω - κ * (w ω - empirical D batch ω) - w ω = κ * (empirical D batch ω - w ω) := by
        ring
      rw [this, abs_mul, abs_of_nonneg hκ]
      refine mul_le_mul_of_nonneg_left ?_ hκ
      rw [abs_le]
      constructor <;> linarith [empirical_nonneg D batch ω, hw.1 ω]
    calc ∑ ω, |w ω - κ * (w ω - empirical D batch ω) - w ω|
        ≤ ∑ ω, κ * (empirical D batch ω + w ω) := Finset.sum_le_sum fun ω _ => e ω
      _ = κ * (1 + ∑ ω, w ω) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, empirical_sum h]
      _ ≤ 2 * κ := by nlinarith [hw.2]

/-- **Steps with different batches** move two weight vectors apart by at most `2κ`. -/
theorem batchStep_l1_diff (D : Finset Ω) {κ : ℚ} (hκ : 0 ≤ κ ∧ κ ≤ 1) (b₁ b₂ : List Ω)
    {u v : Weights Ω} (hu : u.SubProb) (hv : v.SubProb) :
    (batchStep D κ b₁ u).l1 (batchStep D κ b₂ v) ≤ u.l1 v + 2 * κ := by
  by_cases h1 : consistent D b₁ = []
  · have e1 : batchStep D κ b₁ u = u := by simp only [batchStep, h1, ↓reduceIte]
    rw [e1]
    have t := Weights.l1_triangle u v (batchStep D κ b₂ v)
    have m := batchStep_l1_move D hκ.1 b₂ hv
    rw [Weights.l1_comm] at m
    linarith
  · by_cases h2 : consistent D b₂ = []
    · have e2 : batchStep D κ b₂ v = v := by simp only [batchStep, h2, ↓reduceIte]
      rw [e2]
      have t := Weights.l1_triangle (batchStep D κ b₁ u) u v
      have m := batchStep_l1_move D hκ.1 b₁ hu
      linarith
    · simp only [batchStep, h1, h2, ↓reduceIte]
      unfold Weights.l1
      have e : ∀ ω, |u ω - κ * (u ω - empirical D b₁ ω) - (v ω - κ * (v ω - empirical D b₂ ω))| ≤
          (1 - κ) * |u ω - v ω| + κ * (empirical D b₁ ω + empirical D b₂ ω) := by
        intro ω
        have : u ω - κ * (u ω - empirical D b₁ ω) - (v ω - κ * (v ω - empirical D b₂ ω)) =
            (1 - κ) * (u ω - v ω) + κ * (empirical D b₁ ω - empirical D b₂ ω) := by ring
        rw [this]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hκ.2] : (0 : ℚ) ≤ 1 - κ),
          abs_of_nonneg hκ.1]
        have hab : |empirical D b₁ ω - empirical D b₂ ω| ≤
            empirical D b₁ ω + empirical D b₂ ω := by
          rw [abs_le]
          constructor <;> linarith [empirical_nonneg D b₁ ω, empirical_nonneg D b₂ ω]
        nlinarith [hκ.1]
      calc ∑ ω, |u ω - κ * (u ω - empirical D b₁ ω) - (v ω - κ * (v ω - empirical D b₂ ω))|
          ≤ ∑ ω, ((1 - κ) * |u ω - v ω| + κ * (empirical D b₁ ω + empirical D b₂ ω)) :=
            Finset.sum_le_sum fun ω _ => e ω
        _ = (1 - κ) * ∑ ω, |u ω - v ω| + κ * 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              Finset.sum_add_distrib, empirical_sum h1, empirical_sum h2]
            norm_num
        _ ≤ ∑ ω, |u ω - v ω| + 2 * κ := by
            have := Finset.sum_nonneg fun ω (_ : ω ∈ Finset.univ) => abs_nonneg (u ω - v ω)
            nlinarith [hκ.1]

end L1

/-! ## One coupled step of the simulation-based trainer -/

section Coupled

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {σ : Equiv.Perm Ω} {D : Finset Ω}

/-- The second batch is the `σ⁻¹`-image of the first. -/
def batchMatched (σ : Equiv.Perm Ω) (s : List Ω × List Ω) : Bool :=
  decide (s.2 = s.1.map (σ⁻¹ : Equiv.Perm Ω))

/-- The batches correspond and contain a sample consistent with the dataset. -/
def batchGood (σ : Equiv.Perm Ω) (D : Finset Ω) (s : List Ω × List Ω) : Bool :=
  batchMatched σ s && decide (consistent D s.2 ≠ [])

/-- **One coupled step.**  The distance between the relabelled first run and the second run is
multiplied by `1 − κ` when the batches correspond and contain a consistent sample, is unchanged
when they correspond and contain none, and grows by at most `2κ` when they do not correspond. -/
theorem batchStep_coupled_le (hD : ∀ ω, σ ω ∈ D ↔ ω ∈ D) {κ : ℚ} (hκ : 0 ≤ κ ∧ κ ≤ 1)
    {w w' : Weights Ω} (hw : w.SubProb) (hw' : w'.SubProb) (s : List Ω × List Ω) :
    ((batchStep D κ s.1 w).shuffle σ).l1 (batchStep D κ s.2 w') ≤
      (1 - κ * (if batchGood σ D s then 1 else 0)) * (w.shuffle σ).l1 w' +
        2 * κ * (if batchMatched σ s then 0 else 1) := by
  obtain ⟨s₁, s₂⟩ := s
  have hnn := Weights.l1_nonneg (w.shuffle σ) w'
  by_cases hm : s₂ = s₁.map (σ⁻¹ : Equiv.Perm Ω)
  · subst hm
    have hM : batchMatched σ (s₁, s₁.map (σ⁻¹ : Equiv.Perm Ω)) = true := by
      unfold batchMatched
      exact decide_eq_true rfl
    rw [← batchStep_shuffle hD κ s₁ w, batchStep_l1_same D hκ]
    by_cases hc : consistent D (s₁.map (σ⁻¹ : Equiv.Perm Ω)) = []
    · have hG : batchGood σ D (s₁, s₁.map (σ⁻¹ : Equiv.Perm Ω)) = false := by
        unfold batchGood
        rw [hM, Bool.true_and]
        exact decide_eq_false (not_not.mpr hc)
      rw [hG, hM]
      simp only [hc, Bool.false_eq_true, ↓reduceIte, mul_zero, sub_zero, one_mul, add_zero,
        le_refl]
    · have hG : batchGood σ D (s₁, s₁.map (σ⁻¹ : Equiv.Perm Ω)) = true := by
        unfold batchGood
        rw [hM, Bool.true_and]
        exact decide_eq_true hc
      rw [hG, hM]
      simp only [hc, ↓reduceIte, mul_one, mul_zero, add_zero, le_refl]
  · have hM : batchMatched σ (s₁, s₂) = false := by
      unfold batchMatched
      exact decide_eq_false hm
    simp only [batchGood, hM, Bool.false_and, Bool.false_eq_true, ↓reduceIte, mul_zero, sub_zero,
      one_mul, mul_one]
    rw [← batchStep_shuffle hD κ s₁ w]
    exact batchStep_l1_diff D hκ _ _ (hw.shuffle σ) hw'

/-- **The expected distance of two coupled runs, uniformly in time.**  For any coupling `γ` of
the batches (any probability law on pairs of batches), the two runs of the simulation-based
update started from the uniform weights on the dataset satisfy, at every step,

`E ‖w ∘ σ − w'‖₁ ≤ 2 · P(batches do not correspond) / P(they correspond and contain a consistent
sample)`. -/
theorem sgd_coupled_bound (hD : ∀ ω, σ ω ∈ D ↔ ω ∈ D) {κ : ℚ} (hκ : 0 ≤ κ ∧ κ ≤ 1)
    {γ : FinDist (List Ω × List Ω)} (hγ : γ.IsProb) (hp : 0 < γ.probB (batchGood σ D)) (t : ℕ) :
    (coupledLaw (Weights.uniformOn D) γ (batchStep D κ) t).expect
        (fun p => (p.1.shuffle σ).l1 p.2) ≤
      2 * γ.probB (fun s => !batchMatched σ s) / γ.probB (batchGood σ D) := by
  set p := γ.probB (batchGood σ D) with hpdef
  set ε := γ.probB (fun s => !batchMatched σ s) with hεdef
  have hε : 0 ≤ ε := probB_nonneg hγ.1 _
  have hp1 : p ≤ 1 := by
    have := probB_le_mass hγ.1 (batchGood σ D)
    rw [hγ.2] at this
    exact this
  refine coupledLaw_expect_le (Weights.uniformOn D) hγ (batchStep D κ)
    (fun w w' => (w.shuffle σ).l1 w') (fun w w' => w.SubProb ∧ w'.SubProb)
    ⟨uniformOn_subProb D, uniformOn_subProb D⟩
    (fun w w' h s s' => ⟨batchStep_subProb D hκ s h.1, batchStep_subProb D hκ s' h.2⟩)
    (a := 1 - κ * p) (b := 2 * κ * ε) (by nlinarith [hκ.1, hκ.2, hp.le]) ?_ ?_ ?_ t
  · -- one step in expectation
    intro w w' h
    have hpt : ∀ s ∈ γ.outcomes,
        ((batchStep D κ s.2.1 w).shuffle σ).l1 (batchStep D κ s.2.2 w') ≤
          (1 - κ * (if batchGood σ D s.2 then 1 else 0)) * (w.shuffle σ).l1 w' +
            2 * κ * (if batchMatched σ s.2 then 0 else 1) :=
      fun s _ => batchStep_coupled_le hD hκ h.1 h.2 s.2
    refine (expect_mono
      (g := fun s => ((batchStep D κ s.1 w).shuffle σ).l1 (batchStep D κ s.2 w'))
      (g' := fun s => (1 - κ * (if batchGood σ D s then 1 else 0)) * (w.shuffle σ).l1 w' +
        2 * κ * (if batchMatched σ s then 0 else 1)) hγ.1 hpt).trans (le_of_eq ?_)
    have e : (fun s : List Ω × List Ω =>
        (1 - κ * (if batchGood σ D s then 1 else 0)) * (w.shuffle σ).l1 w' +
          2 * κ * (if batchMatched σ s then 0 else 1)) =
        fun s => (w.shuffle σ).l1 w' * 1 +
          ((-(κ * (w.shuffle σ).l1 w')) * (if batchGood σ D s then 1 else 0) +
            2 * κ * (if (!batchMatched σ s) = true then 1 else 0)) := by
      funext s
      rcases Bool.eq_false_or_eq_true (batchMatched σ s) with h1 | h1 <;>
        rcases Bool.eq_false_or_eq_true (batchGood σ D s) with h2 | h2 <;>
        simp only [h1, h2, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;>
        ring
    rw [e, expect_add, expect_add, expect_mul_left, expect_mul_left, expect_mul_left,
      expect_const_one, hγ.2, ← probB_eq_expect, ← probB_eq_expect]
    ring
  · -- the start
    rw [uniformOn_shuffle hD, Weights.l1_self]
    exact div_nonneg (mul_nonneg (by norm_num) hε) hp.le
  · -- the fixed point
    have : (1 - κ * p) * (2 * ε / p) + 2 * κ * ε = 2 * ε / p := by
      field_simp
      ring
    exact le_of_eq this

end Coupled

end Tier0
