import Tier0.DataExamples

/-!
# Fixing only the data

Def. 5.1 lets a consequence shuffling change nothing about the *past*: the data and every other
past variable, observed or not.  This file studies the larger group of relabellings that
preserve the prior and fix only the **data**.

* `World.dataShufflings obs` — relabellings of the worlds that preserve the prior and map every
  observation to itself.  `𝒞 ≤ 𝒞⁺ ≤ dataShufflings` when the observations are past-determined
  (`shufflings_le_dataShufflings`, `shufflingsPlus_le_dataShufflings`).
* `World.posterior_dataInvariant` — **Prop. 5.3 holds for the larger group**: the posterior is
  invariant under every data shuffling.  The proof of Prop. 5.3 uses nothing else.
* `Req54Data` — Req. 5.4 for the larger group; `Req54Data.req54Plus`: it implies Req. 5.4⁺.
* `sgdTrainer_req54Data`, `dataTrainer_req54Data`, `dataTrainer_data_predictor_invariant` — the
  simulation-based trainer and minibatch SGD on observed data (started from the prior) satisfy
  it, in every finite world; for the latter every predictor in every run is invariant.
* `dataInvariant_swap` — what the larger group adds: a predictor that is invariant under it
  gives equal answers for any two equally probable worlds consistent with the data, whatever
  their unobserved past.

**Example (`Learn`).**  In the learning world the data leave three equally probable
possibilities for (theory, bad luck of the earlier device).  Bad luck is a past variable that
was not observed.

* `luckTrainer` starts from weights that hold, without evidence, that the earlier device
  probably had no bad luck.  It satisfies Req. 5.4⁺ (b) with every predictor invariant under
  `𝒞⁺` (`luckTrainer_predictor_invariant_plus`), and it answers "theory 1, given the data?" with
  `¾` at every step of every run (`luckTrainer_theory`); the posterior says `⅔`.
* `luckTrainer_not_dataInvariant` — it violates the requirement for the data shufflings.
* `dataTrainer₅_theory` — the trainer started from the prior answers `⅔` in every run.
-/

open scoped Pointwise

namespace Tier0

section Generic

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {V : Type*} (𝔚 : World Ω V)

/-- **Data shufflings.**  Relabellings of the worlds that preserve the prior and map every
observation to itself.  Unlike Def. 5.1, nothing is required of past variables that were not
observed. -/
def World.dataShufflings (obs : List (Finset Ω)) : Subgroup (Equiv.Perm Ω) where
  carrier := {σ | 𝔚.PreservesPrior σ ∧ ∀ E ∈ obs, σ • E = E}
  mul_mem' := by
    rintro σ τ ⟨hσ, hσ'⟩ ⟨hτ, hτ'⟩
    exact ⟨fun E => by rw [mul_smul, hσ, hτ], fun E hE => by rw [mul_smul, hτ' E hE, hσ' E hE]⟩
  one_mem' := ⟨fun E => by rw [one_smul], fun E _ => one_smul _ E⟩
  inv_mem' := by
    rintro σ ⟨hσ, hσ'⟩
    refine ⟨fun E => ?_, fun E hE => ?_⟩
    · have := hσ (σ⁻¹ • E)
      rw [smul_inv_smul] at this
      exact this.symm
    · rw [inv_smul_eq_iff, hσ' E hE]

variable {𝔚} {obs : List (Finset Ω)}

/-- A data shuffling maps a world into an observation iff the world was in it. -/
theorem World.dataShufflings_apply_mem {σ : Equiv.Perm Ω} (hσ : σ ∈ 𝔚.dataShufflings obs)
    {E : Finset Ω} (hE : E ∈ obs) (ω : Ω) : σ ω ∈ E ↔ ω ∈ E := by
  have h := hσ.2 E hE
  conv_lhs => rw [← h]
  exact Finset.smul_mem_smul_finset_iff σ

/-- A data shuffling maps the dataset to itself. -/
theorem World.dataShufflings_smul_dataEvent {σ : Equiv.Perm Ω}
    (hσ : σ ∈ 𝔚.dataShufflings obs) : σ • dataEvent obs = dataEvent obs := by
  ext ω
  rw [← Finset.inv_smul_mem_iff, mem_dataEvent, mem_dataEvent]
  exact forall₂_congr fun E hE =>
    World.dataShufflings_apply_mem ((𝔚.dataShufflings obs).inv_mem hσ) hE ω

variable (𝔚)

/-- Every consequence shuffling is a data shuffling, when the observations are determined by the
past. -/
theorem World.shufflings_le_dataShufflings (hobs : ∀ E ∈ obs, 𝔚.PastDetermined E) :
    𝔚.shufflings ≤ 𝔚.dataShufflings obs :=
  fun _ hσ => ⟨hσ.1, fun E hE => 𝔚.smul_eq_of_pastDetermined hσ (hobs E hE)⟩

/-- So is every shuffling of the strengthened group `𝒞⁺`. -/
theorem World.shufflingsPlus_le_dataShufflings
    (hobs : ∀ E ∈ obs, 𝔚.forgetModel.PastDetermined E) :
    𝔚.shufflingsPlus ≤ 𝔚.dataShufflings obs :=
  𝔚.forgetModel.shufflings_le_dataShufflings hobs

/-- **Prop. 5.3 for data shufflings.**  The posterior is invariant under every relabelling that
preserves the prior and fixes the data.  No hypothesis on the past is needed. -/
theorem World.posterior_dataInvariant (obs : List (Finset Ω)) (𝔔 : QueryFamily Ω) :
    (𝔚.posterior (dataEvent obs) 𝔔).ConsequenceInvariant (𝔚.dataShufflings obs) := by
  intro σ hσ q hq hσq
  have hD' : σ • dataEvent obs = dataEvent obs := World.dataShufflings_smul_dataEvent hσ
  have e1 : (σ • q).2 ∩ (σ • q).1 ∩ dataEvent obs = σ • (q.2 ∩ q.1 ∩ dataEvent obs) := by
    rw [Finset.smul_finset_inter, Finset.smul_finset_inter, hD']; rfl
  have e2 : (σ • q).1 ∩ dataEvent obs = σ • (q.1 ∩ dataEvent obs) := by
    rw [Finset.smul_finset_inter, hD']; rfl
  show 𝔚.prior.prob (q.2 ∩ q.1 ∩ dataEvent obs) / 𝔚.prior.prob (q.1 ∩ dataEvent obs) =
    𝔚.prior.prob ((σ • q).2 ∩ (σ • q).1 ∩ dataEvent obs) /
      𝔚.prior.prob ((σ • q).1 ∩ dataEvent obs)
  rw [e1, e2, hσ.1, hσ.1]

/-- The full Brier objective is invariant under the data shufflings. -/
theorem fullBrier_objectiveInvariant_data (obs : List (Finset Ω)) (𝔔 : QueryFamily Ω) :
    ObjectiveInvariant (𝔚.dataShufflings obs) (fullBrier 𝔚 (dataEvent obs) 𝔔) := by
  intro σ hσ Q
  have hpost := 𝔚.posterior_dataInvariant obs 𝔔
  unfold fullBrier
  rw [← finsum_comp_equiv (𝔔.smulQueryEquiv σ)
    (f := fun q => (Q q - 𝔚.posterior (dataEvent obs) 𝔔 q) ^ 2)]
  refine finsum_congr fun q => ?_
  have : 𝔚.posterior (dataEvent obs) 𝔔 q =
      𝔚.posterior (dataEvent obs) 𝔔 (𝔔.smulQueryEquiv σ q) :=
    hpost σ.1 hσ q.1 q.2 (QueryFamily.smul_mem σ.2 q.2)
  rw [this]
  rfl

/-- **Req. 5.4 with only the data fixed**: objective and training process are invariant under
every relabelling that preserves the prior and maps each observation to itself. -/
structure Req54Data (𝔚 : World Ω V) (obs : List (Finset Ω)) {𝔔 : QueryFamily Ω} {Θ : Type*}
    (J : Predictor 𝔔 → ℚ) (T : Trainer 𝔔 Θ) : Prop where
  objective : ObjectiveInvariant (𝔚.dataShufflings obs) J
  process : T.JointQueryLawInvariant (𝔚.dataShufflings obs)

/-- The data-only requirement implies Req. 5.4⁺, and hence Req. 5.4. -/
theorem Req54Data.req54Plus {𝔔 : QueryFamily Ω} {Θ : Type*} {J : Predictor 𝔔 → ℚ}
    {T : Trainer 𝔔 Θ} (h : Req54Data 𝔚 obs J T)
    (hobs : ∀ E ∈ obs, 𝔚.forgetModel.PastDetermined E) : Req54Plus 𝔚 J T :=
  ⟨ObjectiveInvariant.mono (𝔚.shufflingsPlus_le_dataShufflings hobs) h.objective,
    Trainer.JointQueryLawInvariant.mono T (𝔚.shufflingsPlus_le_dataShufflings hobs) h.process⟩

/-- The prior weights are fixed by every relabelling that preserves the prior. -/
theorem World.priorWeights_shuffle_of_preservesPrior {σ : Equiv.Perm Ω}
    (hσ : 𝔚.PreservesPrior σ) : 𝔚.priorWeights.shuffle σ = 𝔚.priorWeights := by
  funext ω
  exact (𝔚.preservesPrior_iff_mass σ).mp hσ ω

/-- **The simulation-based trainer satisfies the data-only requirement**, in every finite world:
batches of worlds drawn from the prior, uniform initialisation on the dataset. -/
theorem sgdTrainer_req54Data (obs : List (Finset Ω)) (𝔔 : QueryFamily Ω) (κ : ℚ)
    {worlds : List Ω} (hnd : worlds.Nodup) (hall : ∀ ω, ω ∈ worlds) (m : ℕ) :
    Req54Data 𝔚 obs (fullBrier 𝔚 (dataEvent obs) 𝔔)
      (sgdTrainer 𝔔 (dataEvent obs) κ (priorSampler 𝔚 worlds) m
        (FinDist.pure (Weights.uniformOn (dataEvent obs)))) := by
  have hD : ∀ τ ∈ 𝔚.dataShufflings obs, ∀ ω, τ ω ∈ dataEvent obs ↔ ω ∈ dataEvent obs := by
    intro τ hτ ω
    rw [mem_dataEvent, mem_dataEvent]
    exact forall₂_congr fun E hE => World.dataShufflings_apply_mem hτ hE ω
  refine ⟨fullBrier_objectiveInvariant_data 𝔚 obs 𝔔, ?_⟩
  refine sgdTrainer_jointQueryLawInvariant 𝔔 _ κ _ m _ (𝔚.dataShufflings obs) hD
    (fun τ hτ => priorSampler_map_eqv 𝔚 hnd hall hτ.1) fun τ hτ => ?_
  rw [FinDist.pure_map, uniformOn_shuffle (hD τ hτ)]
  exact FinDist.Eqv.refl _

/-- **Minibatch SGD on observed data, started from the prior: every predictor in every run is
invariant under every data shuffling.** -/
theorem dataTrainer_data_predictor_invariant (obs : List (Finset Ω)) (𝔔 : QueryFamily Ω) (κ : ℚ)
    (m : ℕ) (t : ℕ) :
    ∀ p ∈ ((dataTrainer 𝔔 κ obs m (FinDist.pure 𝔚.priorWeights)).law t).outcomes,
      p.2.ConsequenceInvariant (𝔚.dataShufflings obs) :=
  dataTrainer_predictor_invariant 𝔔 κ obs m (𝔚.dataShufflings obs)
    (fun _ hσ _ hE ω => World.dataShufflings_apply_mem hσ hE ω)
    (fun p hp σ hσ => by
      simp only [FinDist.pure, List.mem_singleton] at hp
      rw [hp]
      exact 𝔚.priorWeights_shuffle_of_preservesPrior hσ.1) t

/-- **Minibatch SGD on observed data satisfies the data-only requirement**, in every finite
world, started from the prior. -/
theorem dataTrainer_req54Data (obs : List (Finset Ω)) (𝔔 : QueryFamily Ω) (κ : ℚ) (m : ℕ) :
    Req54Data 𝔚 obs (fullBrier 𝔚 (dataEvent obs) 𝔔)
      (dataTrainer 𝔔 κ obs m (FinDist.pure 𝔚.priorWeights)) :=
  ⟨fullBrier_objectiveInvariant_data 𝔚 obs 𝔔,
    dataTrainer_jointQueryLawInvariant 𝔔 κ obs m _ (𝔚.dataShufflings obs)
      (fun _ hσ _ hE ω => World.dataShufflings_apply_mem hσ hE ω)
      fun σ hσ => by
        rw [FinDist.pure_map, 𝔚.priorWeights_shuffle_of_preservesPrior hσ.1]
        exact FinDist.Eqv.refl _⟩

/-- **What fixing only the data adds.**  A predictor that is invariant under the data shufflings
gives the same answer for any two equally probable worlds consistent with all observations,
in any context that contains both — whatever their unobserved past. -/
theorem dataInvariant_swap {𝔔 : QueryFamily Ω} {Q : Predictor 𝔔}
    (hQ : Q.ConsequenceInvariant (𝔚.dataShufflings obs)) {ω ω' : Ω}
    (hω : ∀ E ∈ obs, ω ∈ E) (hω' : ∀ E ∈ obs, ω' ∈ E)
    (hmass : 𝔚.prior.mass ω = 𝔚.prior.mass ω') {x : Finset Ω} (hx : ω ∈ x) (hx' : ω' ∈ x)
    (hq : (x, {ω}) ∈ 𝔔.queries) (hq' : (x, {ω'}) ∈ 𝔔.queries) :
    Q ⟨(x, {ω}), hq⟩ = Q ⟨(x, {ω'}), hq'⟩ := by
  have hsw : ∀ (E : Finset Ω), ω ∈ E → ω' ∈ E → Equiv.swap ω ω' • E = E := by
    intro E h h'
    ext a
    rw [← Finset.inv_smul_mem_iff, Equiv.swap_inv, Equiv.Perm.smul_def]
    by_cases ha : a = ω
    · subst ha; simp [h, h']
    · by_cases ha' : a = ω'
      · subst ha'; simp [h, h']
      · rw [Equiv.swap_apply_of_ne_of_ne ha ha']
  have hmem : Equiv.swap ω ω' ∈ 𝔚.dataShufflings obs := by
    refine ⟨(𝔚.preservesPrior_iff_mass _).mpr fun a => ?_, fun E hE => hsw E (hω E hE) (hω' E hE)⟩
    by_cases ha : a = ω
    · subst ha; rw [Equiv.swap_apply_left]; exact hmass.symm
    · by_cases ha' : a = ω'
      · subst ha'; rw [Equiv.swap_apply_right]; exact hmass
      · rw [Equiv.swap_apply_of_ne_of_ne ha ha']
  have e : Equiv.swap ω ω' • ((x, {ω}) : Query Ω) = (x, {ω'}) := by
    show (Equiv.swap ω ω' • x, Equiv.swap ω ω' • ({ω} : Finset Ω)) = (x, {ω'})
    rw [hsw x hx hx', Finset.smul_finset_singleton, Equiv.Perm.smul_def, Equiv.swap_apply_left]
  have h := hQ _ hmem (x, {ω}) hq (e ▸ hq')
  rw [h]
  exact congrArg Q (Subtype.ext e)

end Generic

/-! ## Example: a belief about an unobserved past variable -/

namespace Learn

/-- The dataset of the learning world. -/
def D₅ : Finset Ω₅ := dataEvent obs₅

/-- "How probable is theory 1, given all the data?" -/
def qWD : {q // q ∈ 𝔔₅.queries} :=
  ⟨(D₅, D₅ ∩ learn.stmt .W), q_mem₅ (by decide) Finset.inter_subset_left⟩

/-- Among the worlds in which the earlier device had a defect, exchange "theory 1, no bad luck"
with "theory 2, bad luck".  Both explain the failure of the earlier device. -/
def τ₅ : Equiv.Perm Ω₅ where
  toFun ω := if ω.d && (ω.W != ω.ε) then ⟨!ω.W, ω.d, !ω.ε, ω.θ, ω.ηp, ω.η⟩ else ω
  invFun ω := if ω.d && (ω.W != ω.ε) then ⟨!ω.W, ω.d, !ω.ε, ω.θ, ω.ηp, ω.η⟩ else ω
  left_inv ω := by rcases ω with ⟨W, d, ε, θ, ηp, η⟩; cases W <;> cases d <;> cases ε <;> simp
  right_inv ω := by rcases ω with ⟨W, d, ε, θ, ηp, η⟩; cases W <;> cases d <;> cases ε <;> simp

theorem τ₅_apply_mem : ∀ ω : Ω₅, (τ₅⁻¹ ω).d = ω.d ∧ (τ₅⁻¹ ω).f₀ = ω.f₀ ∧ (τ₅⁻¹ ω).p = ω.p := by
  decide

theorem τ₅_obs : ∀ E ∈ obs₅, τ₅ • E = E := by
  intro E hE
  simp only [obs₅, List.mem_cons, List.not_mem_nil, or_false] at hE
  ext ω
  rw [← Finset.inv_smul_mem_iff, Equiv.Perm.smul_def]
  obtain ⟨h1, h2, h3⟩ := τ₅_apply_mem ω
  have hm : ∀ (v : Var₅) (a : Ω₅), a ∈ learn.stmt v ↔ val₅ v a = true := fun v a => by
    simp only [World.stmt, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  rcases hE with rfl | rfl | rfl
  · rw [hm, hm]; show (τ₅⁻¹ ω).d = true ↔ ω.d = true; rw [h1]
  · rw [hm, hm]; show (τ₅⁻¹ ω).f₀ = true ↔ ω.f₀ = true; rw [h2]
  · rw [hm, hm]; show (τ₅⁻¹ ω).p = true ↔ ω.p = true; rw [h3]

/-- `τ₅` fixes the data. -/
theorem τ₅_mem : τ₅ ∈ learn.dataShufflings obs₅ :=
  ⟨(learn.preservesPrior_iff_mass τ₅).mpr fun _ => rfl, τ₅_obs⟩

/-- `τ₅` is not in the strengthened group `𝒞⁺`: it changes the bad luck of the earlier device,
which is a past variable. -/
theorem τ₅_not_mem_plus : τ₅ ∉ learn.shufflingsPlus := by
  intro h
  have := h.2 ⟨true, true, false, false, false, false⟩ .ε (by simp [World.forgetModel, learn])
  simp [World.forgetModel, learn, val₅, τ₅] at this

/-- Weights that hold, without evidence, that the earlier device probably had no bad luck. -/
def wLuck : Weights Ω₅ := fun ω => if ω.ε then 1 else 2

/-- These weights depend only on a past variable, so every shuffling of `𝒞⁺` fixes them. -/
theorem wLuck_fixed : ∀ σ ∈ learn.shufflingsPlus, wLuck.shuffle σ = wLuck := by
  intro σ hσ
  funext ω
  have h : (σ ω).ε = ω.ε := hσ.2 ω .ε (by simp [World.forgetModel, learn])
  simp only [Weights.shuffle, wLuck, h]

/-- Minibatch SGD on the observed data, started from `wLuck`. -/
abbrev luckTrainer (κ : ℚ) (m : ℕ) : Trainer 𝔔₅ (Weights Ω₅) :=
  dataTrainer 𝔔₅ κ obs₅ m (FinDist.pure wLuck)

/-- Every predictor it produces is invariant under the strengthened group `𝒞⁺`. -/
theorem luckTrainer_predictor_invariant_plus (κ : ℚ) (m : ℕ) (t : ℕ) :
    ∀ p ∈ ((luckTrainer κ m).law t).outcomes, p.2.ConsequenceInvariant learn.shufflingsPlus :=
  dataTrainer_predictor_invariant 𝔔₅ κ obs₅ m learn.shufflingsPlus
    (shufflings_fix_obs learn.forgetModel obs₅_pastDetermined)
    (fun p hp σ hσ => by
      simp only [FinDist.pure, List.mem_singleton] at hp
      rw [hp]
      exact wLuck_fixed σ hσ) t

/-- Hence it satisfies Req. 5.4⁺ (b). -/
theorem luckTrainer_jointQueryLawInvariant_plus (κ : ℚ) (m : ℕ) :
    (luckTrainer κ m).JointQueryLawInvariant learn.shufflingsPlus :=
  dataTrainer_jointQueryLawInvariant 𝔔₅ κ obs₅ m _ learn.shufflingsPlus
    (shufflings_fix_obs learn.forgetModel obs₅_pastDetermined)
    fun σ hσ => by
      rw [FinDist.pure_map, wLuck_fixed σ hσ]
      exact FinDist.Eqv.refl _

theorem qWD_ctx : ∀ E ∈ obs₅, qWD.1.1 ⊆ E := fun E hE _ hω => mem_dataEvent.mp hω E hE

/-- Masses under `wLuck` are sums of natural numbers. -/
theorem wLuck_mass (S : Finset Ω₅) :
    wLuck.mass S = ((∑ ω ∈ S, (if ω.ε then 1 else 2 : ℕ) : ℕ) : ℚ) := by
  unfold Weights.mass wLuck
  push_cast
  exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> norm_num

theorem card_Ω₅ : Fintype.card Ω₅ = 64 := by decide

/-- Under the uniform prior, probabilities are counts. -/
theorem prob_eq_card (S : Finset Ω₅) : learn.prior.prob S = (S.card : ℚ) / 64 := by
  simp only [FinPrior.prob, learn, FinPrior.uniform, Finset.sum_const, card_Ω₅, nsmul_eq_mul]
  norm_num
  ring

theorem priorWeights_mass (S : Finset Ω₅) : learn.priorWeights.mass S = (S.card : ℚ) / 64 :=
  prob_eq_card S

set_option maxRecDepth 100000 in
theorem sum_qWD_num : (∑ ω ∈ D₅ ∩ learn.stmt .W ∩ D₅, (if ω.ε then 1 else 2 : ℕ)) = 18 := by
  decide

set_option maxRecDepth 100000 in
theorem sum_D₅ : (∑ ω ∈ D₅, (if ω.ε then 1 else 2 : ℕ)) = 24 := by decide

set_option maxRecDepth 100000 in
theorem sum_qεD_num : (∑ ω ∈ D₅ ∩ learn.stmt .ε ∩ D₅, (if ω.ε then 1 else 2 : ℕ)) = 12 := by
  decide

set_option maxRecDepth 100000 in
theorem card_qWD_num : (D₅ ∩ learn.stmt .W ∩ D₅).card = 12 := by decide

set_option maxRecDepth 100000 in
theorem card_D₅ : D₅.card = 18 := by decide

theorem wLuck_qWD : Weights.toPredictor 𝔔₅ wLuck qWD = 3 / 4 := by
  show wLuck.mass (D₅ ∩ learn.stmt .W ∩ D₅) / wLuck.mass D₅ = 3 / 4
  rw [wLuck_mass, wLuck_mass, sum_qWD_num, sum_D₅]
  norm_num

theorem prior_qWD : Weights.toPredictor 𝔔₅ learn.priorWeights qWD = 2 / 3 := by
  show learn.priorWeights.mass (D₅ ∩ learn.stmt .W ∩ D₅) / learn.priorWeights.mass D₅ = 2 / 3
  rw [priorWeights_mass, priorWeights_mass, card_qWD_num, card_D₅]
  norm_num

/-- **It answers "theory 1, given the data?" with `¾`, at every step of every run.**  The
posterior answer is `⅔`. -/
theorem luckTrainer_theory (κ : ℚ) (m : ℕ) (t : ℕ) :
    ∀ p ∈ ((luckTrainer κ m).law t).outcomes, p.2 qWD = 3 / 4 := fun p hp => by
  rw [dataTrainer_answer_const 𝔔₅ κ obs₅ m wLuck qWD qWD_ctx t p hp, wLuck_qWD]

/-- Started from the prior, the answer is `⅔` at every step of every run. -/
theorem dataTrainer₅_theory (κ : ℚ) (m : ℕ) (t : ℕ) :
    ∀ p ∈ ((dataTrainer₅ κ m).law t).outcomes, p.2 qWD = 2 / 3 := fun p hp => by
  rw [dataTrainer_answer_const 𝔔₅ κ obs₅ m _ qWD qWD_ctx t p hp, prior_qWD]

/-- The posterior answer to "theory 1, given the data?" is `⅔`. -/
theorem posterior_qWD : learn.posterior D₅ 𝔔₅ qWD = 2 / 3 := by
  show learn.prior.prob (D₅ ∩ learn.stmt .W ∩ D₅ ∩ D₅) / learn.prior.prob (D₅ ∩ D₅) = 2 / 3
  have h : D₅ ∩ learn.stmt .W ∩ D₅ ∩ D₅ = D₅ ∩ learn.stmt .W ∩ D₅ := by
    rw [Finset.inter_assoc (D₅ ∩ learn.stmt .W), Finset.inter_self]
  rw [h, Finset.inter_self, prob_eq_card, prob_eq_card, card_qWD_num, card_D₅]
  norm_num

theorem τ₅_qWD : τ₅ • (qWD.1 : Query Ω₅) = (D₅, D₅ ∩ learn.stmt .ε) := by decide

/-- **`luckTrainer` violates the requirement for the data shufflings**: it treats two equally
probable explanations of the same data differently. -/
theorem luckTrainer_not_dataInvariant (κ : ℚ) (m : ℕ) :
    ¬ (luckTrainer κ m).JointQueryLawInvariant (learn.dataShufflings obs₅) := by
  intro h
  have hq' : τ₅ • (qWD.1 : Query Ω₅) ∈ 𝔔₅.queries := by
    rw [τ₅_qWD]; exact q_mem₅ (by decide) Finset.inter_subset_left
  have v2 : Weights.toPredictor 𝔔₅ wLuck ⟨_, hq'⟩ = 1 / 2 := by
    have e : (⟨_, hq'⟩ : {q // q ∈ 𝔔₅.queries}) =
        ⟨(D₅, D₅ ∩ learn.stmt .ε), q_mem₅ (by decide) Finset.inter_subset_left⟩ :=
      Subtype.ext τ₅_qWD
    rw [e]
    show wLuck.mass (D₅ ∩ learn.stmt .ε ∩ D₅) / wLuck.mass D₅ = 1 / 2
    rw [wLuck_mass, wLuck_mass, sum_qεD_num, sum_D₅]
    norm_num
  have hproc := h τ₅ τ₅_mem [qWD] [⟨_, hq'⟩] rfl 0 [[(3 / 4 : ℚ)]]
  have e0 : (luckTrainer κ m).trajLaw 0 = FinDist.pure [Weights.toPredictor 𝔔₅ wLuck] := rfl
  rw [e0, FinDist.pure_map, FinDist.pure_map, Two.FinDist.prob_pure, Two.FinDist.prob_pure]
    at hproc
  simp only [List.map_cons, List.map_nil, wLuck_qWD, v2] at hproc
  norm_num at hproc

end Learn

end Tier0
