import Tier0.DataGroup

/-!
# A graded requirement in multiplicative form

Def. 5.1 asks a shuffling to preserve the prior exactly.  `Tier0/Approx.lean` grades this by the
total-variation distance between the prior and its image, and bounds how far the *laws* of the
answers can be apart; that bound grows with the length of training.  This file grades the
requirement differently: by the largest *ratio* by which a relabelling changes the prior
probability of a world, and with bounds on the *answers themselves* that hold at every step.

* `Weights.RatioBounded σ ρ w` — `σ` changes every weight by at most the factor `ρ`, in both
  directions.  `World.PriorRatio σ ρ` is this for the prior.
* `Weights.RatioBounded.toPredictor_le` — then every answer changes by at most the factor `ρ²`.
* `Weights.RatioBounded.toPredictor_odds_le` — and so do the odds between any two targets in the
  same context.
* `World.posterior_ratio`, `World.posterior_odds_ratio` — **Prop. 5.3, graded.**  If `σ` fixes the
  dataset and changes the prior by at most the factor `ρ`, the posterior answers to `q` and `σq`
  differ by at most the factor `ρ²`.  For `ρ = 1` this is Prop. 5.3
  (`World.posterior_ratio_one`).
* `dataTrainer_answers_ratio`, `dataTrainer_prior_answers_ratio` — **minibatch SGD on observed
  data meets the same bound in every run, at every step**: started from the prior, its answers
  to `q` and `σq` never differ by more than the posterior's own factor `ρ²`.
* `sgdTrainer_mean_asymmetry`, `sgdTrainer_mean_asymmetry_le` — the simulation-based trainer:
  the asymmetry of its *mean* weights between `ω` and `σω` is, at step `t`, exactly
  `1 − (1 − κ')^t` times the asymmetry of the posterior weights.  It never exceeds the
  posterior's, however long training runs.

**Description length** (`Two`).  With prior weights `⅔` and `⅓` for the two theories — theory 2
one bit longer under a prior proportional to `2^(−length)` — the swap has ratio `2`
(`swap_priorRatio`).  Minibatch SGD on the data keeps the answers for the two theories within
the factor `4` (`dataTrainerLen_theory_ratio`).  Weights that go with the shorter theory alone
satisfy no such bound for any constant (`wShort_no_ratio`).
-/

open scoped Pointwise

namespace Tier0

/-! ## Arithmetic -/

/-- If the numerator grows by at most the factor `ρ` and the denominator shrinks by at most the
factor `ρ`, the quotient grows by at most `ρ²`. -/
theorem ratio_div_le {a b a' b' ρ : ℚ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hb' : 0 ≤ b') (hρ : 0 ≤ ρ)
    (hab : a ≤ b) (h1 : a' ≤ ρ * a) (h2 : b ≤ ρ * b') : a' / b' ≤ ρ ^ 2 * (a / b) := by
  have hb : 0 ≤ b := ha.trans hab
  rcases eq_or_lt_of_le hb' with hb0 | hbpos
  · rw [← hb0, div_zero]
    exact mul_nonneg (sq_nonneg ρ) (div_nonneg ha hb)
  rcases eq_or_lt_of_le hb with hb0 | hbp
  · have ha0 : a = 0 := le_antisymm (hb0 ▸ hab) ha
    have ha'0 : a' = 0 := le_antisymm (by rw [ha0, mul_zero] at h1; exact h1) ha'
    rw [ha'0, zero_div, ha0, zero_div, mul_zero]
  · rw [div_le_iff₀ hbpos]
    have h3 : ρ * a * b ≤ ρ * a * (ρ * b') := mul_le_mul_of_nonneg_left h2 (mul_nonneg hρ ha)
    calc a' ≤ ρ * a := h1
      _ = ρ * a * b / b := by field_simp
      _ ≤ ρ * a * (ρ * b') / b := div_le_div_of_nonneg_right h3 hbp.le
      _ = ρ ^ 2 * (a / b) * b' := by ring

/-- The corresponding statement for a quotient of two quotients with common denominators. -/
theorem ratio_odds_le {a a' c c' b b' ρ : ℚ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hb' : 0 ≤ b') (hρ : 0 ≤ ρ) (h1 : a' ≤ ρ * a) (h2 : c ≤ ρ * c') :
    a' / b' * (c / b) ≤ ρ ^ 2 * (a / b * (c' / b')) := by
  have key : a' * c ≤ ρ ^ 2 * (a * c') :=
    calc a' * c ≤ ρ * a * (ρ * c') := mul_le_mul h1 h2 hc (mul_nonneg hρ ha)
      _ = ρ ^ 2 * (a * c') := by ring
  have e1 : a' / b' * (c / b) = a' * c / (b * b') := by rw [div_mul_div_comm, mul_comm b' b]
  have e2 : ρ ^ 2 * (a / b * (c' / b')) = ρ ^ 2 * (a * c') / (b * b') := by
    rw [div_mul_div_comm]; ring
  rw [e1, e2]
  exact div_le_div_of_nonneg_right key (mul_nonneg hb hb')

/-! ## Weights that a relabelling changes by a bounded factor -/

section Weights

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- `σ` changes every weight by at most the factor `ρ`, in both directions. -/
def Weights.RatioBounded (σ : Equiv.Perm Ω) (ρ : ℚ) (w : Weights Ω) : Prop :=
  ∀ ω, w (σ ω) ≤ ρ * w ω ∧ w ω ≤ ρ * w (σ ω)

variable {σ : Equiv.Perm Ω} {ρ : ℚ} {w : Weights Ω}

omit [Fintype Ω] in
/-- Then it changes the mass of every event by at most the factor `ρ`. -/
theorem Weights.RatioBounded.mass_smul (h : w.RatioBounded σ ρ) (E : Finset Ω) :
    w.mass (σ • E) ≤ ρ * w.mass E ∧ w.mass E ≤ ρ * w.mass (σ • E) := by
  rw [← Weights.mass_shuffle]
  unfold Weights.mass Weights.shuffle
  rw [Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun ω _ => (h ω).1, Finset.sum_le_sum fun ω _ => (h ω).2⟩

omit [Fintype Ω] [DecidableEq Ω] in
theorem Weights.mass_nonneg' (hw : ∀ ω, 0 ≤ w ω) (E : Finset Ω) : 0 ≤ w.mass E :=
  Finset.sum_nonneg fun ω _ => hw ω

omit [Fintype Ω] [DecidableEq Ω] in
theorem Weights.mass_mono' (hw : ∀ ω, 0 ≤ w ω) {E F : Finset Ω} (h : E ⊆ F) :
    w.mass E ≤ w.mass F :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun ω _ _ => hw ω

omit [Fintype Ω] in
/-- **Answers change by at most the factor `ρ²`.**  For nonnegative weights that `σ` changes by
at most the factor `ρ`, the answers to `q` and to `σq` are within the factor `ρ²` of each
other, whenever both are queries. -/
theorem Weights.RatioBounded.toPredictor_le (h : w.RatioBounded σ ρ) (hw : ∀ ω, 0 ≤ w ω)
    (hρ : 0 ≤ ρ) (𝔔 : QueryFamily Ω) (q : Query Ω) (hq : q ∈ 𝔔.queries)
    (hσq : σ • q ∈ 𝔔.queries) :
    Weights.toPredictor 𝔔 w ⟨σ • q, hσq⟩ ≤ ρ ^ 2 * Weights.toPredictor 𝔔 w ⟨q, hq⟩ ∧
      Weights.toPredictor 𝔔 w ⟨q, hq⟩ ≤ ρ ^ 2 * Weights.toPredictor 𝔔 w ⟨σ • q, hσq⟩ := by
  have e : (σ • q).2 ∩ (σ • q).1 = σ • (q.2 ∩ q.1) := by
    rw [Finset.smul_finset_inter]; rfl
  have e' : (σ • q).1 = σ • q.1 := rfl
  show w.mass ((σ • q).2 ∩ (σ • q).1) / w.mass (σ • q).1 ≤
      ρ ^ 2 * (w.mass (q.2 ∩ q.1) / w.mass q.1) ∧
    w.mass (q.2 ∩ q.1) / w.mass q.1 ≤
      ρ ^ 2 * (w.mass ((σ • q).2 ∩ (σ • q).1) / w.mass (σ • q).1)
  rw [e, e']
  have hn := Weights.mass_nonneg' hw
  exact ⟨ratio_div_le (hn _) (hn _) (hn _) hρ (Weights.mass_mono' hw Finset.inter_subset_right)
      (h.mass_smul _).1 (h.mass_smul _).2,
    ratio_div_le (hn _) (hn _) (hn _) hρ
      (Weights.mass_mono' hw (Finset.smul_finset_subset_smul_finset Finset.inter_subset_right))
      (h.mass_smul _).2 (h.mass_smul _).1⟩

omit [Fintype Ω] in
/-- **Odds change by at most the factor `ρ²`.**  For two queries `q₁`, `q₂` with the same
context: the ratio of the answers to `σq₁` and `σq₂` is at most `ρ²` times the ratio of the
answers to `q₁` and `q₂` (stated without division).  With `q₂` the complement of `q₁` this is a
bound on the odds. -/
theorem Weights.RatioBounded.toPredictor_odds_le (h : w.RatioBounded σ ρ) (hw : ∀ ω, 0 ≤ w ω)
    (hρ : 0 ≤ ρ) (𝔔 : QueryFamily Ω) (q₁ q₂ : Query Ω) (hctx : q₁.1 = q₂.1)
    (h₁ : q₁ ∈ 𝔔.queries) (h₂ : q₂ ∈ 𝔔.queries) (hσ₁ : σ • q₁ ∈ 𝔔.queries)
    (hσ₂ : σ • q₂ ∈ 𝔔.queries) :
    Weights.toPredictor 𝔔 w ⟨σ • q₁, hσ₁⟩ * Weights.toPredictor 𝔔 w ⟨q₂, h₂⟩ ≤
      ρ ^ 2 * (Weights.toPredictor 𝔔 w ⟨q₁, h₁⟩ * Weights.toPredictor 𝔔 w ⟨σ • q₂, hσ₂⟩) := by
  have e₁ : (σ • q₁).2 ∩ (σ • q₁).1 = σ • (q₁.2 ∩ q₁.1) := by
    rw [Finset.smul_finset_inter]; rfl
  have e₂ : (σ • q₂).2 ∩ (σ • q₂).1 = σ • (q₂.2 ∩ q₂.1) := by
    rw [Finset.smul_finset_inter]; rfl
  have c₁ : (σ • q₁).1 = σ • q₂.1 := by rw [← hctx]; rfl
  have c₂ : (σ • q₂).1 = σ • q₂.1 := rfl
  show w.mass ((σ • q₁).2 ∩ (σ • q₁).1) / w.mass (σ • q₁).1 *
      (w.mass (q₂.2 ∩ q₂.1) / w.mass q₂.1) ≤
    ρ ^ 2 * (w.mass (q₁.2 ∩ q₁.1) / w.mass q₁.1 *
      (w.mass ((σ • q₂).2 ∩ (σ • q₂).1) / w.mass (σ • q₂).1))
  rw [e₁, e₂, c₁, c₂, hctx]
  have hn := Weights.mass_nonneg' hw
  exact ratio_odds_le (hn _) (hn _) (hn _) (hn _) hρ (h.mass_smul _).1 (h.mass_smul _).2

end Weights

/-! ## The posterior -/

section World

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {V : Type*} (𝔚 : World Ω V)

/-- `σ` changes the prior probability of every world by at most the factor `ρ`. -/
def World.PriorRatio (σ : Equiv.Perm Ω) (ρ : ℚ) : Prop := 𝔚.priorWeights.RatioBounded σ ρ

variable {𝔚} {σ : Equiv.Perm Ω} {ρ : ℚ}

/-- A relabelling that preserves the prior has ratio `1`. -/
theorem World.priorRatio_one (hσ : 𝔚.PreservesPrior σ) : 𝔚.PriorRatio σ 1 := fun ω => by
  have h := (𝔚.preservesPrior_iff_mass σ).mp hσ ω
  simp only [World.priorWeights, one_mul]
  exact ⟨h.le, h.ge⟩

theorem World.restrictedPrior_nonneg (D : Finset Ω) (ω : Ω) : 0 ≤ 𝔚.restrictedPrior D ω := by
  unfold World.restrictedPrior
  split_ifs
  · exact 𝔚.prior.mass_nonneg ω
  · exact le_rfl

theorem World.restrictedPrior_ratio (h : 𝔚.PriorRatio σ ρ) {D : Finset Ω}
    (hD : ∀ ω, σ ω ∈ D ↔ ω ∈ D) : (𝔚.restrictedPrior D).RatioBounded σ ρ := by
  intro ω
  unfold World.restrictedPrior
  by_cases hω : ω ∈ D
  · simp only [(hD ω).mpr hω, hω, ↓reduceIte]
    exact h ω
  · have hσω : σ ω ∉ D := fun hc => hω ((hD ω).mp hc)
    simp only [hσω, hω, ↓reduceIte, mul_zero, le_refl, and_self]

/-- **Prop. 5.3, graded.**  If `σ` maps the dataset to itself and changes the prior probability
of every world by at most the factor `ρ`, then the posterior answers to `q` and to `σq` are
within the factor `ρ²` of each other. -/
theorem World.posterior_ratio (h : 𝔚.PriorRatio σ ρ) (hρ : 0 ≤ ρ) {D : Finset Ω}
    (hD : ∀ ω, σ ω ∈ D ↔ ω ∈ D) (𝔔 : QueryFamily Ω) (q : Query Ω) (hq : q ∈ 𝔔.queries)
    (hσq : σ • q ∈ 𝔔.queries) :
    𝔚.posterior D 𝔔 ⟨σ • q, hσq⟩ ≤ ρ ^ 2 * 𝔚.posterior D 𝔔 ⟨q, hq⟩ ∧
      𝔚.posterior D 𝔔 ⟨q, hq⟩ ≤ ρ ^ 2 * 𝔚.posterior D 𝔔 ⟨σ • q, hσq⟩ := by
  rw [← 𝔚.restrictedPrior_readout]
  exact (World.restrictedPrior_ratio h hD).toPredictor_le (𝔚.restrictedPrior_nonneg D) hρ 𝔔 q hq
    hσq

/-- The same for posterior odds between two targets in one context. -/
theorem World.posterior_odds_ratio (h : 𝔚.PriorRatio σ ρ) (hρ : 0 ≤ ρ) {D : Finset Ω}
    (hD : ∀ ω, σ ω ∈ D ↔ ω ∈ D) (𝔔 : QueryFamily Ω) (q₁ q₂ : Query Ω) (hctx : q₁.1 = q₂.1)
    (h₁ : q₁ ∈ 𝔔.queries) (h₂ : q₂ ∈ 𝔔.queries) (hσ₁ : σ • q₁ ∈ 𝔔.queries)
    (hσ₂ : σ • q₂ ∈ 𝔔.queries) :
    𝔚.posterior D 𝔔 ⟨σ • q₁, hσ₁⟩ * 𝔚.posterior D 𝔔 ⟨q₂, h₂⟩ ≤
      ρ ^ 2 * (𝔚.posterior D 𝔔 ⟨q₁, h₁⟩ * 𝔚.posterior D 𝔔 ⟨σ • q₂, hσ₂⟩) := by
  rw [← 𝔚.restrictedPrior_readout]
  exact (World.restrictedPrior_ratio h hD).toPredictor_odds_le (𝔚.restrictedPrior_nonneg D) hρ 𝔔
    q₁ q₂ hctx h₁ h₂ hσ₁ hσ₂

/-- For `ρ = 1` the graded statement is Prop. 5.3 itself: equal answers. -/
theorem World.posterior_ratio_one (hσ : 𝔚.PreservesPrior σ) {D : Finset Ω}
    (hD : ∀ ω, σ ω ∈ D ↔ ω ∈ D) (𝔔 : QueryFamily Ω) (q : Query Ω) (hq : q ∈ 𝔔.queries)
    (hσq : σ • q ∈ 𝔔.queries) :
    𝔚.posterior D 𝔔 ⟨σ • q, hσq⟩ = 𝔚.posterior D 𝔔 ⟨q, hq⟩ := by
  have h := World.posterior_ratio (World.priorRatio_one hσ) zero_le_one hD 𝔔 q hq hσq
  simp only [one_pow, one_mul] at h
  exact le_antisymm h.1 h.2

/-! ## Minibatch SGD on observed data: the same bound in every run, at every step -/

omit [Fintype Ω] in
theorem obsBatchStep_nonneg {κ : ℚ} (hκ : 0 ≤ κ ∧ κ ≤ 1) (batch : List (Finset Ω))
    {w : Weights Ω} (hw : ∀ ω, 0 ≤ w ω) : ∀ ω, 0 ≤ obsBatchStep κ batch w ω := by
  intro ω
  rw [obsBatchStep_apply]
  refine mul_nonneg (hw ω) (List.prod_nonneg fun x hx => ?_)
  simp only [List.mem_map] at hx
  obtain ⟨E, _, rfl⟩ := hx
  split_ifs
  · exact zero_le_one
  · linarith [hκ.2]

omit [Fintype Ω] in
/-- A step on a batch of observations that `σ` maps to themselves keeps the ratio bound. -/
theorem obsBatchStep_ratio {batch : List (Finset Ω)}
    (h : ∀ E ∈ batch, ∀ ω, σ ω ∈ E ↔ ω ∈ E) {κ : ℚ} (hκ : 0 ≤ κ ∧ κ ≤ 1) {w : Weights Ω}
    (hw : w.RatioBounded σ ρ) : (obsBatchStep κ batch w).RatioBounded σ ρ := by
  intro ω
  rw [obsBatchStep_apply, obsBatchStep_apply]
  have hF : (batch.map fun E => if σ ω ∈ E then (1 : ℚ) else 1 - κ) =
      batch.map fun E => if ω ∈ E then (1 : ℚ) else 1 - κ :=
    List.map_congr_left fun E hE => by simp only [h E hE ω]
  rw [hF]
  have hnn : 0 ≤ (batch.map fun E => if ω ∈ E then (1 : ℚ) else 1 - κ).prod :=
    List.prod_nonneg fun x hx => by
      simp only [List.mem_map] at hx
      obtain ⟨E, _, rfl⟩ := hx
      split_ifs
      · exact zero_le_one
      · linarith [hκ.2]
  constructor
  · calc w (σ ω) * _ ≤ ρ * w ω * _ := mul_le_mul_of_nonneg_right (hw ω).1 hnn
      _ = ρ * (w ω * _) := by ring
  · calc w ω * _ ≤ ρ * w (σ ω) * _ := mul_le_mul_of_nonneg_right (hw ω).2 hnn
      _ = ρ * (w (σ ω) * _) := by ring

omit [Fintype Ω] in
/-- Every weight vector the trainer can reach is nonnegative and keeps the ratio bound of the
initial weights. -/
theorem dataTrainer_ratio (𝔔 : QueryFamily Ω) {κ : ℚ} (hκ : 0 ≤ κ ∧ κ ≤ 1)
    (obs : List (Finset Ω)) (m : ℕ) {μ : FinDist (Weights Ω)}
    (hobs : ∀ E ∈ obs, ∀ ω, σ ω ∈ E ↔ ω ∈ E)
    (hμ : ∀ p ∈ μ.outcomes, (∀ ω, 0 ≤ p.2 ω) ∧ p.2.RatioBounded σ ρ) (t : ℕ) :
    ∀ p ∈ ((dataTrainer 𝔔 κ obs m μ).paramLaw t).outcomes,
      (∀ ω, 0 ≤ p.2 ω) ∧ p.2.RatioBounded σ ρ :=
  dataTrainer_forall 𝔔 κ obs m (fun w => (∀ ω, 0 ≤ w ω) ∧ w.RatioBounded σ ρ) hμ
    (fun batch hb _ hw =>
      ⟨obsBatchStep_nonneg hκ batch hw.1,
        obsBatchStep_ratio (fun E hE => hobs E (hb E hE)) hκ hw.2⟩) t

omit [Fintype Ω] in
/-- **The graded requirement, for every run and every step.**  If `σ` maps each observation to
itself and changes the initial weights by at most the factor `ρ`, then at every step of every
run the answers to `q` and to `σq` are within the factor `ρ²` of each other. -/
theorem dataTrainer_answers_ratio (𝔔 : QueryFamily Ω) {κ : ℚ} (hκ : 0 ≤ κ ∧ κ ≤ 1)
    (obs : List (Finset Ω)) (m : ℕ) {μ : FinDist (Weights Ω)} (hρ : 0 ≤ ρ)
    (hobs : ∀ E ∈ obs, ∀ ω, σ ω ∈ E ↔ ω ∈ E)
    (hμ : ∀ p ∈ μ.outcomes, (∀ ω, 0 ≤ p.2 ω) ∧ p.2.RatioBounded σ ρ) (t : ℕ) (q : Query Ω)
    (hq : q ∈ 𝔔.queries) (hσq : σ • q ∈ 𝔔.queries) :
    ∀ p ∈ ((dataTrainer 𝔔 κ obs m μ).law t).outcomes,
      p.2 ⟨σ • q, hσq⟩ ≤ ρ ^ 2 * p.2 ⟨q, hq⟩ ∧ p.2 ⟨q, hq⟩ ≤ ρ ^ 2 * p.2 ⟨σ • q, hσq⟩ := by
  intro p hp
  simp only [Trainer.law, FinDist.map_outcomes, List.mem_map] at hp
  obtain ⟨r, hr, rfl⟩ := hp
  obtain ⟨hnn, hrat⟩ := dataTrainer_ratio 𝔔 hκ obs m hobs hμ t r hr
  exact hrat.toPredictor_le hnn hρ 𝔔 q hq hσq

variable (𝔚)

/-- **Started from the prior, minibatch SGD on observed data shows no more asymmetry than the
posterior**: in every run and at every step, its answers to `q` and `σq` are within `ρ²`, for
every `σ` that fixes the observations and changes the prior by at most the factor `ρ`. -/
theorem dataTrainer_prior_answers_ratio (h : 𝔚.PriorRatio σ ρ) (hρ : 0 ≤ ρ) (𝔔 : QueryFamily Ω)
    {κ : ℚ} (hκ : 0 ≤ κ ∧ κ ≤ 1) (obs : List (Finset Ω)) (m : ℕ)
    (hobs : ∀ E ∈ obs, ∀ ω, σ ω ∈ E ↔ ω ∈ E) (t : ℕ) (q : Query Ω) (hq : q ∈ 𝔔.queries)
    (hσq : σ • q ∈ 𝔔.queries) :
    ∀ p ∈ ((dataTrainer 𝔔 κ obs m (FinDist.pure 𝔚.priorWeights)).law t).outcomes,
      p.2 ⟨σ • q, hσq⟩ ≤ ρ ^ 2 * p.2 ⟨q, hq⟩ ∧ p.2 ⟨q, hq⟩ ≤ ρ ^ 2 * p.2 ⟨σ • q, hσq⟩ :=
  dataTrainer_answers_ratio 𝔔 hκ obs m hρ hobs
    (fun p hp => by
      simp only [FinDist.pure, List.mem_singleton] at hp
      rw [hp]
      exact ⟨fun ω => 𝔚.prior.mass_nonneg ω, h⟩) t q hq hσq

/-! ## The simulation-based trainer: mean weights, uniformly in time -/

/-- **The asymmetry of the mean weights is a fraction of the posterior's, at every step.**  For
the simulation-based trainer started from the uniform weights on the dataset, and any
relabelling that maps the dataset to itself: the difference between the mean weights of `σω`
and of `ω` after `t` steps is `1 − (1 − κ')^t` times the difference of their posterior
weights. -/
theorem sgdTrainer_mean_asymmetry (D : Finset Ω) {worlds : List Ω} (hnd : worlds.Nodup)
    (hall : ∀ ω, ω ∈ worlds) (𝔔 : QueryFamily Ω) (κ : ℚ) (m : ℕ)
    (hD : ∀ ω, σ ω ∈ D ↔ ω ∈ D) (t : ℕ) (ω : Ω) :
    ((sgdTrainer 𝔔 D κ (priorSampler 𝔚 worlds) m
        (FinDist.pure (Weights.uniformOn D))).paramLaw t).expect (fun w => w (σ ω)) -
      ((sgdTrainer 𝔔 D κ (priorSampler 𝔚 worlds) m
        (FinDist.pure (Weights.uniformOn D))).paramLaw t).expect (fun w => w ω) =
      (1 - (1 - effectiveStep 𝔚 D κ m) ^ t) *
        (𝔚.posteriorMass D (σ ω) - 𝔚.posteriorMass D ω) := by
  have h1 := sgdTrainer_mean 𝔚 D hnd hall 𝔔 κ m (FinDist.isProb_pure (Weights.uniformOn D)) t
    (σ ω)
  have h2 := sgdTrainer_mean 𝔚 D hnd hall 𝔔 κ m (FinDist.isProb_pure (Weights.uniformOn D)) t ω
  rw [FinDist.expect_pure] at h1 h2
  have hu : Weights.uniformOn D (σ ω) = Weights.uniformOn D ω := by
    simp only [Weights.uniformOn, hD ω]
  rw [hu] at h1
  linear_combination h1 - h2

/-- **Hence it never exceeds the posterior's asymmetry**, however long training runs (effective
step size in `[0, 1]`). -/
theorem sgdTrainer_mean_asymmetry_le (D : Finset Ω) {worlds : List Ω} (hnd : worlds.Nodup)
    (hall : ∀ ω, ω ∈ worlds) (𝔔 : QueryFamily Ω) {κ : ℚ} {m : ℕ}
    (hκ : 0 ≤ effectiveStep 𝔚 D κ m ∧ effectiveStep 𝔚 D κ m ≤ 1)
    (hD : ∀ ω, σ ω ∈ D ↔ ω ∈ D) (t : ℕ) (ω : Ω) :
    |((sgdTrainer 𝔔 D κ (priorSampler 𝔚 worlds) m
        (FinDist.pure (Weights.uniformOn D))).paramLaw t).expect (fun w => w (σ ω)) -
      ((sgdTrainer 𝔔 D κ (priorSampler 𝔚 worlds) m
        (FinDist.pure (Weights.uniformOn D))).paramLaw t).expect (fun w => w ω)| ≤
      |𝔚.posteriorMass D (σ ω) - 𝔚.posteriorMass D ω| := by
  rw [sgdTrainer_mean_asymmetry 𝔚 D hnd hall 𝔔 κ m hD t ω, abs_mul]
  have h0 : 0 ≤ (1 - effectiveStep 𝔚 D κ m) ^ t := pow_nonneg (by linarith [hκ.2]) t
  have h1 : (1 - effectiveStep 𝔚 D κ m) ^ t ≤ 1 :=
    pow_le_one₀ (by linarith [hκ.2]) (by linarith [hκ.1])
  have habs : |1 - (1 - effectiveStep 𝔚 D κ m) ^ t| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  calc |1 - (1 - effectiveStep 𝔚 D κ m) ^ t| * |𝔚.posteriorMass D (σ ω) - 𝔚.posteriorMass D ω|
      ≤ 1 * |𝔚.posteriorMass D (σ ω) - 𝔚.posteriorMass D ω| :=
        mul_le_mul_of_nonneg_right habs (abs_nonneg _)
    _ = _ := one_mul _

end World

/-! ## Description length: theories that differ by one bit -/

namespace Two

/-- The two-theory world with prior weights `⅔` and `⅓`: under a prior proportional to
`2^(−length)`, theory 2 has a description one bit longer than theory 1. -/
def lenWorld : World Ω₂ Var₂ := twoWorld (2 / 3) ⟨by norm_num, by norm_num⟩

/-- The swap of the two theories changes every prior probability by at most the factor `2`. -/
theorem swap_priorRatio : lenWorld.PriorRatio swap 2 := by
  rintro ⟨W, θ, ηp, η⟩
  cases W <;>
    simp only [World.priorWeights, lenWorld, twoWorld, theoryPrior, swap_apply, Theory.other] <;>
    constructor <;> norm_num

/-- The swap maps the observation "flagged" to itself. -/
theorem swap_D₂ : ∀ E ∈ [D₂], ∀ ω, swap ω ∈ E ↔ ω ∈ E := by
  intro E hE ω
  simp only [List.mem_singleton] at hE
  rw [hE, mem_D₂, mem_D₂]
  rfl

/-- **One bit of description length, at most a factor four in the answers.**  Minibatch SGD on
the observed data, started from the prior with weights `⅔` and `⅓`: at every step of every run
the answers for the two theories are within the factor `4 = 2²` of each other. -/
theorem dataTrainerLen_theory_ratio {κ : ℚ} (hκ : 0 ≤ κ ∧ κ ≤ 1) (m : ℕ) (t : ℕ) :
    ∀ p ∈ ((dataTrainer 𝔔₂ κ [D₂] m (FinDist.pure lenWorld.priorWeights)).law t).outcomes,
      p.2 qW₂ ≤ 4 * p.2 qW₁ ∧ p.2 qW₁ ≤ 4 * p.2 qW₂ := by
  intro p hp
  have hq' : swap • ((D₂, two.stmt .W₁ ∩ D₂) : Query Ω₂) ∈ 𝔔₂.queries :=
    swap_smul_qW₁ ▸ qW₂_mem
  have h := dataTrainer_prior_answers_ratio lenWorld swap_priorRatio (by norm_num) 𝔔₂ hκ [D₂] m
    swap_D₂ t _ qW₁_mem hq' p hp
  have e : (⟨_, hq'⟩ : {q // q ∈ 𝔔₂.queries}) = qW₂ := Subtype.ext swap_smul_qW₁
  rw [e] at h
  norm_num at h
  exact h

/-- Weights that go with the shorter theory alone. -/
def wShort : Weights Ω₂ := fun ω => if ω.W = .T₁ then 1 else 0

theorem wShort_qW₁ : Weights.toPredictor 𝔔₂ wShort qW₁ = 1 := by
  show wShort.mass (two.stmt .W₁ ∩ D₂ ∩ D₂) / wShort.mass D₂ = 1
  have h1 : wShort.mass (two.stmt .W₁ ∩ D₂ ∩ D₂) = 6 := by
    unfold Weights.mass wShort
    rw [Finset.sum_boole]
    have : (Finset.filter (fun ω : Ω₂ => ω.W = .T₁) (two.stmt .W₁ ∩ D₂ ∩ D₂)).card = 6 := by
      decide
    rw [this]; norm_num
  have h2 : wShort.mass D₂ = 6 := by
    unfold Weights.mass wShort
    rw [Finset.sum_boole]
    have : (Finset.filter (fun ω : Ω₂ => ω.W = .T₁) D₂).card = 6 := by decide
    rw [this]; norm_num
  rw [h1, h2]
  norm_num

theorem wShort_qW₂ : Weights.toPredictor 𝔔₂ wShort qW₂ = 0 := by
  show wShort.mass (two.stmt .W₂ ∩ D₂ ∩ D₂) / wShort.mass D₂ = 0
  have h1 : wShort.mass (two.stmt .W₂ ∩ D₂ ∩ D₂) = 0 := by
    unfold Weights.mass wShort
    rw [Finset.sum_boole]
    have : (Finset.filter (fun ω : Ω₂ => ω.W = .T₁) (two.stmt .W₂ ∩ D₂ ∩ D₂)).card = 0 := by
      decide
    rw [this]; norm_num
  rw [h1, zero_div]

/-- **"Go with the shorter theory" has no finite constant**: no factor bounds the answer for
theory 1 by the answer for theory 2. -/
theorem wShort_no_ratio (c : ℚ) :
    ¬ (Weights.toPredictor 𝔔₂ wShort qW₁ ≤ c * Weights.toPredictor 𝔔₂ wShort qW₂) := by
  rw [wShort_qW₁, wShort_qW₂, mul_zero]
  norm_num

end Two

end Tier0
