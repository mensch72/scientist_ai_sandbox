import Tier0.Convergence
import Tier0.Close

/-!
# Minibatch SGD on observed data

The stochastic trainer of `Tier0/SGD.lean` draws its batches from the *prior*: it simulates
worlds and uses the dataset as a filter.  Ordinary minibatch training draws its batches from the
*observed data*.  This file formalises that.

* The data are a list `obs` of observed statements (events known to be true).  The dataset of
  the earlier files is their conjunction, `dataEvent obs`.
* `obsLoss E w = ½ ∑_{ω ∉ E} (w ω)²` penalises weight on worlds that contradict the observation
  `E`.  `obsStep κ E` is the gradient step of size `κ` on this loss (`obsLoss_expand`): it
  multiplies the weight of every world outside `E` by `1 − κ` and leaves the others alone.
* `dataTrainer` — each step draws `m` observations uniformly at random from `obs` (with
  replacement) and applies their gradient steps.  The prior enters only through the initial
  weights.

Results.

* `Trainer.ofSampler_jointQueryLawInvariant_of_fixedSamples` — for a trainer whose random draws
  are not moved by the shufflings, Req. 5.4 (b) follows from a parameter map that preserves the
  initial law and commutes with *each* possible update.
* `dataTrainer_jointQueryLawInvariant` — Req. 5.4 (b) for every group that fixes the
  observations and preserves the initial law.
* `dataTrainer_predictor_invariant` — **if the initial weights are fixed by the group, every
  predictor in every run is itself consequence-invariant**, although training is random.  The
  chance in this trainer is a choice among past observations, which no shuffling moves.
* `dataTrainer_prior_predictor_invariant`, `dataTrainer_req54`, `dataTrainer_req54Plus` — started
  from the prior weights, in every finite world with past-determined observations.
* `dataLoss_eq_zero_iff`, `obsBatchStep_of_mem`, `dataTrainer_weight_const`,
  `dataTrainer_answer_const` — the data loss vanishes for *every* weight vector supported on the
  dataset; training never changes the weight of a world consistent with all observations, and
  therefore never changes an answer whose context contains all the data.  What the trained
  predictor says about the future, given the data, is decided by the initialisation alone.
* `dataTrainer_mean`, `dataTrainer_mean_converges` — the mean weight of a world that contradicts
  some observation decays geometrically to zero.
-/

open scoped Pointwise

namespace Tier0

/-! ## Trainers whose random draws are not moved by the shufflings -/

section Abstract

variable {Ω : Type*} [DecidableEq Ω] {𝔔 : QueryFamily Ω} {Θ S : Type*}

/-- **Symmetry theorem for training on observed data.**  Suppose the samples are things no
shuffling moves (observed data points, or batches of them).  If every `σ ∈ G` is realised by a
map on parameters that preserves the initial law, commutes with the update for *each* sample
that can be drawn, and answers `q` as the original parameter answers `σq`, then the trainer
satisfies Req. 5.4 (b) for `G`.  Compare `Trainer.ofSampler_jointQueryLawInvariant`, where the
samples are moved and only the *law* of the update is equivariant. -/
theorem Trainer.ofSampler_jointQueryLawInvariant_of_fixedSamples [DecidableEq Θ]
    {G : Subgroup (Equiv.Perm Ω)} (init : FinDist Θ) (ρ : FinDist S) (upd : S → Θ → Θ)
    (readout : Θ → Predictor 𝔔)
    (h : ∀ σ ∈ G, ∃ actΘ : Θ → Θ, FinDist.Eqv (init.map actΘ) init ∧
      (∀ p ∈ ρ.outcomes, ∀ θ, upd p.2 (actΘ θ) = actΘ (upd p.2 θ)) ∧
      ∀ θ (q : Query Ω) (hq : q ∈ 𝔔.queries) (hσq : σ • q ∈ 𝔔.queries),
        readout (actΘ θ) ⟨q, hq⟩ = readout θ ⟨σ • q, hσq⟩) :
    (Trainer.ofSampler init ρ upd readout).JointQueryLawInvariant G := by
  refine Trainer.jointQueryLawInvariant_of_paramSymmetry _ fun σ hσ => ?_
  obtain ⟨act, hinit, hupd, hread⟩ := h σ hσ
  refine ⟨act, ⟨hinit.prob, fun θ => ?_⟩, hread⟩
  have e : (ρ.map fun s => upd s θ).map act = ρ.map fun s => upd s (act θ) := by
    rw [FinDist.map_map]
    exact FinDist.map_congr fun p hp => (hupd p hp θ).symm
  exact (FinDist.Eqv.of_eq e).prob

end Abstract

/-! ## Independent draws: supports and expectations of products -/

namespace FinDist

variable {α : Type*}

/-- Every element of a list of independent draws is a possible single draw. -/
theorem iid_outcomes_mem (ρ : FinDist α) (n : ℕ) :
    ∀ p ∈ (iid ρ n).outcomes, ∀ a ∈ p.2, ∃ r ∈ ρ.outcomes, r.2 = a := by
  induction n with
  | zero =>
    intro p hp a ha
    simp only [iid, pure, List.mem_singleton] at hp
    subst hp
    simp at ha
  | succ n ih =>
    intro p hp a ha
    simp only [iid, FinDist.bind, map_outcomes, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨r, hr, q, ⟨p', hp', rfl⟩, rfl⟩ := hp
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨r, hr, rfl⟩
    · exact ih p' hp' a ha

/-- The expectation of a product over independent draws is the product of the expectations. -/
theorem iid_expect_prod (ρ : FinDist α) (g : α → ℚ) (n : ℕ) :
    (iid ρ n).expect (fun l => (l.map g).prod) = ρ.expect g ^ n := by
  induction n with
  | zero => simp [iid, expect_pure]
  | succ n ih =>
    have e : ∀ a : α, ((iid ρ n).map fun l => a :: l).expect (fun l => (l.map g).prod) =
        ρ.expect g ^ n * g a := by
      intro a
      rw [expect_map']
      have : ((fun l : List α => (l.map g).prod) ∘ fun l => a :: l) =
          fun l => g a * (l.map g).prod := by
        funext l; simp
      rw [this, expect_mul_left, ih, mul_comm]
    simp only [iid]
    rw [expect_bind, funext e, expect_mul_left, pow_succ]

/-- The expectation under the uniform distribution on a list is the average. -/
theorem expect_uniform (l : List α) (g : α → ℚ) :
    (uniform l).expect g = (l.map g).sum / l.length := by
  simp only [expect, uniform, List.map_map]
  have e : ∀ a : α, ((fun p : ℚ × α => p.1 * g p.2) ∘ fun a => (1 / (l.length : ℚ), a)) a =
      (l.length : ℚ)⁻¹ * g a := fun a => by simp
  rw [List.map_congr_left (fun a _ => e a), List.sum_map_mul_left, div_eq_mul_inv, mul_comm]

end FinDist

/-! ## Observations, their loss, and the gradient step -/

section Weights

variable {Ω : Type*} [DecidableEq Ω]

/-- **The step for one observation `E`.**  The weight of every world that contradicts `E` is
multiplied by `1 − κ`; the other weights are not changed. -/
def obsStep (κ : ℚ) (E : Finset Ω) (w : Weights Ω) : Weights Ω :=
  fun ω => if ω ∈ E then w ω else (1 - κ) * w ω

/-- The gradient of `obsLoss E` at `w`: the weights of the worlds that contradict `E`. -/
def obsGrad (E : Finset Ω) (w : Weights Ω) : Weights Ω := fun ω => if ω ∈ E then 0 else w ω

/-- `obsStep` is the step of size `κ` against `obsGrad`. -/
theorem obsStep_eq (κ : ℚ) (E : Finset Ω) (w : Weights Ω) (ω : Ω) :
    obsStep κ E w ω = w ω - κ * obsGrad E w ω := by
  unfold obsStep obsGrad
  split_ifs <;> ring

/-- **The minibatch step**: the steps for the observations of the batch, one after another. -/
def obsBatchStep (κ : ℚ) (batch : List (Finset Ω)) (w : Weights Ω) : Weights Ω :=
  batch.foldl (fun w E => obsStep κ E w) w

@[simp] theorem obsBatchStep_nil (κ : ℚ) (w : Weights Ω) : obsBatchStep κ [] w = w := rfl

theorem obsBatchStep_cons (κ : ℚ) (E : Finset Ω) (batch : List (Finset Ω)) (w : Weights Ω) :
    obsBatchStep κ (E :: batch) w = obsBatchStep κ batch (obsStep κ E w) := rfl

/-- Closed form of the minibatch step: the weight of `ω` is multiplied by `1 − κ` once for each
observation of the batch that `ω` contradicts. -/
theorem obsBatchStep_apply (κ : ℚ) (batch : List (Finset Ω)) (w : Weights Ω) (ω : Ω) :
    obsBatchStep κ batch w ω =
      w ω * (batch.map fun E => if ω ∈ E then (1 : ℚ) else 1 - κ).prod := by
  induction batch generalizing w with
  | nil => simp
  | cons E batch ih =>
    rw [obsBatchStep_cons, ih, List.map_cons, List.prod_cons]
    unfold obsStep
    split_ifs <;> ring

/-- A world consistent with every observation of the batch keeps its weight. -/
theorem obsBatchStep_of_mem (κ : ℚ) {batch : List (Finset Ω)} (w : Weights Ω) {ω : Ω}
    (h : ∀ E ∈ batch, ω ∈ E) : obsBatchStep κ batch w ω = w ω := by
  rw [obsBatchStep_apply]
  have : (batch.map fun E => if ω ∈ E then (1 : ℚ) else 1 - κ) = batch.map fun _ => (1 : ℚ) :=
    List.map_congr_left fun E hE => by simp [h E hE]
  rw [this]
  simp

/-- The step for an observation commutes with every relabelling of the worlds that maps the
observation to itself. -/
theorem obsStep_shuffle {σ : Equiv.Perm Ω} {E : Finset Ω} (hE : ∀ ω, σ ω ∈ E ↔ ω ∈ E) (κ : ℚ)
    (w : Weights Ω) : obsStep κ E (w.shuffle σ) = (obsStep κ E w).shuffle σ := by
  funext ω
  simp only [obsStep, Weights.shuffle, hE ω]

/-- The minibatch step commutes with every relabelling of the worlds that maps each observation
of the batch to itself.  Unlike `batchStep_shuffle`, the batch is not relabelled. -/
theorem obsBatchStep_shuffle {σ : Equiv.Perm Ω} {batch : List (Finset Ω)}
    (h : ∀ E ∈ batch, ∀ ω, σ ω ∈ E ↔ ω ∈ E) (κ : ℚ) (w : Weights Ω) :
    obsBatchStep κ batch (w.shuffle σ) = (obsBatchStep κ batch w).shuffle σ := by
  induction batch generalizing w with
  | nil => rfl
  | cons E batch ih =>
    rw [obsBatchStep_cons, obsBatchStep_cons,
      obsStep_shuffle (h E List.mem_cons_self), ih fun E' hE' => h E' (List.mem_cons_of_mem _ hE')]

/-- Nonnegative weights stay nonnegative, positive weights positive (`0 ≤ κ < 1`). -/
theorem obsBatchStep_pos {κ : ℚ} (hκ : 0 ≤ κ ∧ κ < 1) (batch : List (Finset Ω)) {w : Weights Ω}
    (hw : ∀ ω, 0 < w ω) : ∀ ω, 0 < obsBatchStep κ batch w ω := by
  intro ω
  rw [obsBatchStep_apply]
  refine mul_pos (hw ω) (List.prod_pos fun x hx => ?_)
  simp only [List.mem_map] at hx
  obtain ⟨E, _, rfl⟩ := hx
  split_ifs
  · exact one_pos
  · linarith [hκ.2]

/-- **Minibatch SGD on observed data.**  Each step draws `m` of the observations `obs`
independently and uniformly at random and applies their gradient steps.  `μ` is the initial
law. -/
def dataTrainer (𝔔 : QueryFamily Ω) (κ : ℚ) (obs : List (Finset Ω)) (m : ℕ)
    (μ : FinDist (Weights Ω)) : Trainer 𝔔 (Weights Ω) :=
  Trainer.ofSampler μ (FinDist.iid (FinDist.uniform obs) m) (obsBatchStep κ)
    (Weights.toPredictor 𝔔)

omit [DecidableEq Ω] in
/-- Every batch the trainer can draw consists of observations. -/
theorem batch_subset_obs (obs : List (Finset Ω)) (m : ℕ) :
    ∀ p ∈ (FinDist.iid (FinDist.uniform obs) m).outcomes, ∀ E ∈ p.2, E ∈ obs := by
  intro p hp E hE
  obtain ⟨r, hr, rfl⟩ := FinDist.iid_outcomes_mem _ m p hp E hE
  simp only [FinDist.uniform, List.mem_map] at hr
  obtain ⟨E', hE', rfl⟩ := hr
  exact hE'

/-- A property of weights that holds initially and is preserved by the step for every batch of
observations holds for every weight vector the trainer can reach. -/
theorem dataTrainer_forall (𝔔 : QueryFamily Ω) (κ : ℚ) (obs : List (Finset Ω)) (m : ℕ)
    {μ : FinDist (Weights Ω)} (P : Weights Ω → Prop) (hμ : ∀ p ∈ μ.outcomes, P p.2)
    (hstep : ∀ batch : List (Finset Ω), (∀ E ∈ batch, E ∈ obs) → ∀ w, P w →
      P (obsBatchStep κ batch w)) (t : ℕ) :
    ∀ p ∈ ((dataTrainer 𝔔 κ obs m μ).paramLaw t).outcomes, P p.2 := by
  refine Trainer.paramLaw_forall _ P hμ ?_ t
  intro w hw q hq
  simp only [dataTrainer, Trainer.ofSampler, FinDist.map_outcomes, List.mem_map] at hq
  obtain ⟨s, hs, rfl⟩ := hq
  exact hstep s.2 (batch_subset_obs obs m s hs) w hw

/-! ### Invariance -/

/-- **Req. 5.4 (b) for minibatch SGD on observed data**, for every group of relabellings that map
each observation to itself and preserve the initial law. -/
theorem dataTrainer_jointQueryLawInvariant [Fintype Ω] (𝔔 : QueryFamily Ω) (κ : ℚ) (obs : List (Finset Ω))
    (m : ℕ) (μ : FinDist (Weights Ω)) (G : Subgroup (Equiv.Perm Ω))
    (hobs : ∀ σ ∈ G, ∀ E ∈ obs, ∀ ω, σ ω ∈ E ↔ ω ∈ E)
    (hμ : ∀ σ ∈ G, FinDist.Eqv (μ.map (Weights.shuffle σ)) μ) :
    (dataTrainer 𝔔 κ obs m μ).JointQueryLawInvariant G := by
  refine Trainer.ofSampler_jointQueryLawInvariant_of_fixedSamples _ _ _ _ fun σ hσ => ?_
  refine ⟨Weights.shuffle σ, hμ σ hσ, fun p hp w => ?_, fun w q hq hσq => ?_⟩
  · exact obsBatchStep_shuffle (fun E hE => hobs σ hσ E (batch_subset_obs obs m p hp E hE)) κ w
  · exact Weights.toPredictor_shuffle_apply 𝔔 σ w q hq hσq

/-- **Every predictor in every run is invariant.**  If the group maps each observation to itself
and fixes every initial weight vector, then every weight vector the trainer can reach is fixed
by the group. -/
theorem dataTrainer_weights_fixed (𝔔 : QueryFamily Ω) (κ : ℚ) (obs : List (Finset Ω)) (m : ℕ)
    {μ : FinDist (Weights Ω)} (G : Subgroup (Equiv.Perm Ω))
    (hobs : ∀ σ ∈ G, ∀ E ∈ obs, ∀ ω, σ ω ∈ E ↔ ω ∈ E)
    (hμ : ∀ p ∈ μ.outcomes, ∀ σ ∈ G, p.2.shuffle σ = p.2) (t : ℕ) :
    ∀ p ∈ ((dataTrainer 𝔔 κ obs m μ).paramLaw t).outcomes, ∀ σ ∈ G, p.2.shuffle σ = p.2 :=
  dataTrainer_forall 𝔔 κ obs m (fun w => ∀ σ ∈ G, w.shuffle σ = w) hμ
    (fun batch hb w hw σ hσ => by
      rw [← obsBatchStep_shuffle (fun E hE => hobs σ hσ E (hb E hE)) κ w, hw σ hσ]) t

/-- Hence every predictor it can produce is consequence-invariant under the group (Def. 5.2,
first bullet), although the training process is random. -/
theorem dataTrainer_predictor_invariant (𝔔 : QueryFamily Ω) (κ : ℚ) (obs : List (Finset Ω))
    (m : ℕ) {μ : FinDist (Weights Ω)} (G : Subgroup (Equiv.Perm Ω))
    (hobs : ∀ σ ∈ G, ∀ E ∈ obs, ∀ ω, σ ω ∈ E ↔ ω ∈ E)
    (hμ : ∀ p ∈ μ.outcomes, ∀ σ ∈ G, p.2.shuffle σ = p.2) (t : ℕ) :
    ∀ p ∈ ((dataTrainer 𝔔 κ obs m μ).law t).outcomes, p.2.ConsequenceInvariant G := by
  intro p hp
  simp only [Trainer.law, FinDist.map_outcomes, List.mem_map] at hp
  obtain ⟨r, hr, rfl⟩ := hp
  exact Weights.toPredictor_consequenceInvariant 𝔔 G
    (dataTrainer_weights_fixed 𝔔 κ obs m G hobs hμ t r hr)

/-! ### What the data decide and what they leave open -/

/-- Started from one weight vector, the weight of a world consistent with all observations never
changes, in any run. -/
theorem dataTrainer_weight_const (𝔔 : QueryFamily Ω) (κ : ℚ) (obs : List (Finset Ω)) (m : ℕ)
    (w₀ : Weights Ω) {ω : Ω} (hω : ∀ E ∈ obs, ω ∈ E) (t : ℕ) :
    ∀ p ∈ ((dataTrainer 𝔔 κ obs m (FinDist.pure w₀)).paramLaw t).outcomes, p.2 ω = w₀ ω :=
  dataTrainer_forall 𝔔 κ obs m (fun w => w ω = w₀ ω)
    (fun p hp => by
      simp only [FinDist.pure, List.mem_singleton] at hp
      rw [hp])
    (fun batch hb w hw => by
      rw [obsBatchStep_of_mem κ w fun E hE => hω E (hb E hE), hw]) t

/-- **Training on data never changes an answer whose context contains all the data.**  For a
query whose context implies every observation, every predictor in every run answers as the
initial predictor does. -/
theorem dataTrainer_answer_const (𝔔 : QueryFamily Ω) (κ : ℚ) (obs : List (Finset Ω)) (m : ℕ)
    (w₀ : Weights Ω) (q : {q // q ∈ 𝔔.queries}) (hq : ∀ E ∈ obs, q.1.1 ⊆ E) (t : ℕ) :
    ∀ p ∈ ((dataTrainer 𝔔 κ obs m (FinDist.pure w₀)).law t).outcomes,
      p.2 q = Weights.toPredictor 𝔔 w₀ q := by
  intro p hp
  simp only [Trainer.law, FinDist.map_outcomes, List.mem_map] at hp
  obtain ⟨r, hr, rfl⟩ := hp
  have hconst : ∀ ω ∈ q.1.1, r.2 ω = w₀ ω := fun ω hω =>
    dataTrainer_weight_const 𝔔 κ obs m w₀ (fun E hE => hq E hE hω) t r hr
  show (dataTrainer 𝔔 κ obs m (FinDist.pure w₀)).readout r.2 q = _
  show r.2.mass (q.1.2 ∩ q.1.1) / r.2.mass q.1.1 = w₀.mass (q.1.2 ∩ q.1.1) / w₀.mass q.1.1
  have e1 : r.2.mass (q.1.2 ∩ q.1.1) = w₀.mass (q.1.2 ∩ q.1.1) :=
    Finset.sum_congr rfl fun ω hω => hconst ω (Finset.mem_of_mem_inter_right hω)
  have e2 : r.2.mass q.1.1 = w₀.mass q.1.1 := Finset.sum_congr rfl fun ω hω => hconst ω hω
  rw [e1, e2]

/-! ### The mean weight of a world that contradicts the data -/

/-- The fraction of the observations that the world `ω` contradicts. -/
def missFrac (obs : List (Finset Ω)) (ω : Ω) : ℚ :=
  ((obs.filter fun E => ω ∉ E).length : ℚ) / obs.length

theorem sum_obs_factor (κ : ℚ) (obs : List (Finset Ω)) (ω : Ω) :
    (obs.map fun E => if ω ∈ E then (1 : ℚ) else 1 - κ).sum =
      obs.length - κ * (obs.filter fun E => ω ∉ E).length := by
  induction obs with
  | nil => simp
  | cons E obs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    by_cases h : ω ∈ E
    · simp [h]; ring
    · simp [h]; ring

/-- One uniformly drawn observation multiplies the weight of `ω` by `1 − κ · missFrac` on
average. -/
theorem expect_obs_factor (κ : ℚ) {obs : List (Finset Ω)} (hobs : obs ≠ []) (ω : Ω) :
    (FinDist.uniform obs).expect (fun E => if ω ∈ E then (1 : ℚ) else 1 - κ) =
      1 - κ * missFrac obs ω := by
  have hlen : (obs.length : ℚ) ≠ 0 := by
    exact_mod_cast (List.length_pos_iff.mpr hobs).ne'
  rw [FinDist.expect_uniform, sum_obs_factor, missFrac]
  field_simp

/-- **Mean weights under minibatch SGD on observed data.**  After `t` steps with batch size `m`,
the mean weight of `ω` is the initial mean times `(1 − κ · missFrac ω)^(m·t)`. -/
theorem dataTrainer_mean (𝔔 : QueryFamily Ω) (κ : ℚ) {obs : List (Finset Ω)} (hobs : obs ≠ [])
    (m : ℕ) (μ : FinDist (Weights Ω)) (t : ℕ) (ω : Ω) :
    ((dataTrainer 𝔔 κ obs m μ).paramLaw t).expect (fun w => w ω) =
      ((1 - κ * missFrac obs ω) ^ m) ^ t * μ.expect (fun w => w ω) := by
  have hstep : ∀ w : Weights Ω, ((dataTrainer 𝔔 κ obs m μ).step w).expect (fun w' => w' ω) =
      (1 - κ * missFrac obs ω) ^ m * w ω := by
    intro w
    show ((FinDist.iid (FinDist.uniform obs) m).map fun s => obsBatchStep κ s w).expect _ = _
    rw [FinDist.expect_map']
    have : ((fun w' : Weights Ω => w' ω) ∘ fun s => obsBatchStep κ s w) =
        fun s => w ω * (s.map fun E => if ω ∈ E then (1 : ℚ) else 1 - κ).prod := by
      funext s; exact obsBatchStep_apply κ s w ω
    rw [this, FinDist.expect_mul_left, FinDist.iid_expect_prod, expect_obs_factor κ hobs, mul_comm]
  induction t with
  | zero => simp [Trainer.paramLaw, dataTrainer, Trainer.ofSampler]
  | succ t ih =>
    rw [Trainer.paramLaw, FinDist.expect_bind, funext hstep, FinDist.expect_mul_left, ih]
    ring

/-- **The mean weight of every world that contradicts some observation tends to zero**
(`0 < κ ≤ 1`, batch size at least one). -/
theorem dataTrainer_mean_converges (𝔔 : QueryFamily Ω) {κ : ℚ} (hκ : 0 < κ ∧ κ ≤ 1)
    {obs : List (Finset Ω)} {m : ℕ} (hm : 0 < m) (μ : FinDist (Weights Ω)) {ω : Ω}
    (hω : ∃ E ∈ obs, ω ∉ E) {ε : ℚ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t ≥ T,
      |((dataTrainer 𝔔 κ obs m μ).paramLaw t).expect (fun w => w ω)| < ε := by
  obtain ⟨E, hE, hωE⟩ := hω
  have hobs : obs ≠ [] := List.ne_nil_of_mem hE
  have hlen : 0 < (obs.length : ℚ) := by exact_mod_cast List.length_pos_iff.mpr hobs
  have hfilt : 0 < ((obs.filter fun E => ω ∉ E).length : ℚ) := by
    exact_mod_cast List.length_pos_of_mem (List.mem_filter.mpr ⟨hE, by simpa using hωE⟩)
  have hle : ((obs.filter fun E => ω ∉ E).length : ℚ) ≤ obs.length := by
    exact_mod_cast List.length_filter_le _ _
  have hf0 : 0 < missFrac obs ω := div_pos hfilt hlen
  have hf1 : missFrac obs ω ≤ 1 := (div_le_one hlen).mpr hle
  set r := 1 - κ * missFrac obs ω with hr
  have hr0 : 0 ≤ r := by
    have : κ * missFrac obs ω ≤ 1 := by nlinarith [hκ.1, hκ.2]
    linarith
  have hr1 : r < 1 := by
    have : 0 < κ * missFrac obs ω := mul_pos hκ.1 hf0
    linarith
  have hrm0 : 0 ≤ r ^ m := pow_nonneg hr0 m
  have hrm1 : r ^ m < 1 := pow_lt_one₀ hr0 hr1 hm.ne'
  obtain ⟨T, hT⟩ := geom_eventually_small hrm0 hrm1 (μ.expect fun w => w ω) hε
  refine ⟨T, fun t ht => ?_⟩
  rw [dataTrainer_mean 𝔔 κ hobs m μ t ω, abs_mul, abs_pow, abs_of_nonneg hrm0]
  exact hT t ht

end Weights

/-! ## The data loss -/

section Loss

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The loss of one observation: half the squared weight on the worlds that contradict it. -/
def obsLoss (E : Finset Ω) (w : Weights Ω) : ℚ := ∑ ω ∈ Finset.univ \ E, w ω ^ 2 / 2

/-- **`obsGrad` is the gradient of `obsLoss`**: the exact second-order expansion. -/
theorem obsLoss_expand (E : Finset Ω) (w h : Weights Ω) :
    obsLoss E (fun ω => w ω + h ω) =
      obsLoss E w + ∑ ω, obsGrad E w ω * h ω + obsLoss E h := by
  have e : ∑ ω, obsGrad E w ω * h ω = ∑ ω ∈ Finset.univ \ E, w ω * h ω := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω => ω ∈ E)]
    have h1 : ∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ E), obsGrad E w ω * h ω = 0 :=
      Finset.sum_eq_zero fun ω hω => by
        simp only [Finset.mem_filter] at hω
        simp [obsGrad, hω.2]
    have h2 : Finset.univ.filter (fun ω => ¬ ω ∈ E) = Finset.univ \ E := by
      ext ω; simp
    rw [h1, zero_add, h2]
    exact Finset.sum_congr rfl fun ω hω => by
      simp only [Finset.mem_sdiff] at hω
      simp [obsGrad, hω.2]
  rw [e]
  unfold obsLoss
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ => by ring

/-- The data loss: the sum of the losses of the observations. -/
def dataLoss (obs : List (Finset Ω)) (w : Weights Ω) : ℚ := (obs.map fun E => obsLoss E w).sum

theorem obsLoss_nonneg (E : Finset Ω) (w : Weights Ω) : 0 ≤ obsLoss E w :=
  Finset.sum_nonneg fun ω _ => by positivity

theorem obsLoss_eq_zero_iff (E : Finset Ω) (w : Weights Ω) :
    obsLoss E w = 0 ↔ ∀ ω, ω ∉ E → w ω = 0 := by
  unfold obsLoss
  rw [Finset.sum_eq_zero_iff_of_nonneg fun ω _ => by positivity]
  constructor
  · intro h ω hω
    have := h ω (by simp [hω])
    have h2 : w ω ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (two_ne_zero) |>.mp h2
  · intro h ω hω
    simp only [Finset.mem_sdiff] at hω
    rw [h ω hω.2]; norm_num

theorem dataLoss_nonneg (obs : List (Finset Ω)) (w : Weights Ω) : 0 ≤ dataLoss obs w :=
  List.sum_nonneg fun x hx => by
    simp only [List.mem_map] at hx
    obtain ⟨E, _, rfl⟩ := hx
    exact obsLoss_nonneg E w

/-- **Many weight vectors fit the data equally well.**  The data loss is zero exactly for the
weight vectors that put no weight on a world contradicting some observation.  The loss says
nothing about how the weight is distributed among the worlds consistent with the data. -/
theorem dataLoss_eq_zero_iff (obs : List (Finset Ω)) (w : Weights Ω) :
    dataLoss obs w = 0 ↔ ∀ E ∈ obs, ∀ ω, ω ∉ E → w ω = 0 := by
  induction obs with
  | nil => simp [dataLoss]
  | cons E obs ih =>
    have h1 := obsLoss_nonneg E w
    have h2 := dataLoss_nonneg obs w
    have e : dataLoss (E :: obs) w = obsLoss E w + dataLoss obs w := by simp [dataLoss]
    rw [e, List.forall_mem_cons, ← ih, ← obsLoss_eq_zero_iff]
    constructor
    · intro h; exact ⟨by linarith, by linarith⟩
    · rintro ⟨a, b⟩; rw [a, b, add_zero]

end Loss

/-! ## Finite worlds: observations determined by the past, initial weights from the prior -/

section World

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {V : Type*} (𝔚 : World Ω V)

/-- The prior as a weight vector. -/
def World.priorWeights : Weights Ω := fun ω => 𝔚.prior.mass ω

/-- The prior weights are fixed by every consequence shuffling. -/
theorem World.priorWeights_shuffle {σ : Equiv.Perm Ω} (hσ : σ ∈ 𝔚.shufflings) :
    𝔚.priorWeights.shuffle σ = 𝔚.priorWeights := by
  funext ω
  exact (𝔚.preservesPrior_iff_mass σ).mp hσ.1 ω

/-- The dataset: the worlds consistent with all observations. -/
def dataEvent (obs : List (Finset Ω)) : Finset Ω :=
  Finset.univ.filter fun ω => obs.all fun E => decide (ω ∈ E) = true

theorem mem_dataEvent {obs : List (Finset Ω)} {ω : Ω} : ω ∈ dataEvent obs ↔ ∀ E ∈ obs, ω ∈ E := by
  simp [dataEvent]

/-- A conjunction of past-determined observations is past-determined. -/
theorem dataEvent_pastDetermined {obs : List (Finset Ω)} (h : ∀ E ∈ obs, 𝔚.PastDetermined E) :
    𝔚.PastDetermined (dataEvent obs) := fun ω ω' hag => by
  rw [mem_dataEvent, mem_dataEvent]
  exact forall₂_congr fun E hE => h E hE ω ω' hag

variable {obs : List (Finset Ω)} (hobs : ∀ E ∈ obs, 𝔚.PastDetermined E)

include hobs

/-- A consequence shuffling maps every past-determined observation to itself. -/
theorem shufflings_fix_obs : ∀ σ ∈ 𝔚.shufflings, ∀ E ∈ obs, ∀ ω, σ ω ∈ E ↔ ω ∈ E :=
  fun _ hσ E hE ω => hobs E hE _ _ (hσ.2 ω)

/-- **Group-agnostic invariance for training on observed data.**  In any finite world with
past-determined observations, minibatch SGD on the data, started from an initial law that the
consequence shufflings preserve, satisfies Req. 5.4 (b) for the whole group `𝒞`. -/
theorem dataTrainer_shufflings_jointQueryLawInvariant (𝔔 : QueryFamily Ω) (κ : ℚ) (m : ℕ)
    (μ : FinDist (Weights Ω))
    (hμ : ∀ σ ∈ 𝔚.shufflings, FinDist.Eqv (μ.map (Weights.shuffle σ)) μ) :
    (dataTrainer 𝔔 κ obs m μ).JointQueryLawInvariant 𝔚.shufflings :=
  dataTrainer_jointQueryLawInvariant 𝔔 κ obs m μ 𝔚.shufflings (shufflings_fix_obs 𝔚 hobs) hμ

/-- **Started from the prior, every predictor in every run is consequence-invariant** under the
whole group `𝒞`, on every query family, for every step size and batch size. -/
theorem dataTrainer_prior_predictor_invariant (𝔔 : QueryFamily Ω) (κ : ℚ) (m : ℕ) (t : ℕ) :
    ∀ p ∈ ((dataTrainer 𝔔 κ obs m (FinDist.pure 𝔚.priorWeights)).law t).outcomes,
      p.2.ConsequenceInvariant 𝔚.shufflings :=
  dataTrainer_predictor_invariant 𝔔 κ obs m 𝔚.shufflings (shufflings_fix_obs 𝔚 hobs)
    (fun p hp σ hσ => by
      simp only [FinDist.pure, List.mem_singleton] at hp
      rw [hp]
      exact 𝔚.priorWeights_shuffle hσ) t

/-- **Req. 5.4 for minibatch SGD on observed data**, started from the prior, with the full Brier
objective for the dataset `dataEvent obs`. -/
theorem dataTrainer_req54 (𝔔 : QueryFamily Ω) (κ : ℚ) (m : ℕ) :
    Req54 𝔚 (fullBrier 𝔚 (dataEvent obs) 𝔔)
      (dataTrainer 𝔔 κ obs m (FinDist.pure 𝔚.priorWeights)) :=
  ⟨fullBrier_objectiveInvariant 𝔚 (dataEvent_pastDetermined 𝔚 hobs) 𝔔,
    dataTrainer_shufflings_jointQueryLawInvariant 𝔚 hobs 𝔔 κ m _ fun σ hσ => by
      rw [FinDist.pure_map, 𝔚.priorWeights_shuffle hσ]
      exact FinDist.Eqv.refl _⟩

/-! ### The limit is the posterior -/

omit hobs [DecidableEq Ω] in
/-- The statement of a past variable is past-determined. -/
theorem World.stmt_pastDetermined {v : V} (hv : v ∈ 𝔚.past) : 𝔚.PastDetermined (𝔚.stmt v) :=
  fun ω ω' h => by
    simp only [World.stmt, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h v hv]

/-- The prior restricted to a dataset: prior weight on the worlds consistent with the data, zero
elsewhere.  It is the posterior up to normalisation. -/
def World.restrictedPrior (D : Finset Ω) : Weights Ω :=
  fun ω => if ω ∈ D then 𝔚.prior.mass ω else 0

omit hobs in
/-- The restricted prior reads out as the posterior, on every query family. -/
theorem World.restrictedPrior_readout (D : Finset Ω) (𝔔 : QueryFamily Ω) :
    Weights.toPredictor 𝔔 (𝔚.restrictedPrior D) = 𝔚.posterior D 𝔔 := by
  have hm : ∀ E : Finset Ω, (𝔚.restrictedPrior D).mass E = 𝔚.prior.prob (E ∩ D) := fun E => by
    unfold Weights.mass World.restrictedPrior FinPrior.prob
    rw [Finset.sum_ite_mem]
  funext q
  show (𝔚.restrictedPrior D).mass (q.1.2 ∩ q.1.1) / (𝔚.restrictedPrior D).mass q.1.1 = _
  rw [hm, hm]
  rfl

omit hobs [Fintype Ω] in
theorem missFrac_eq_zero {ω : Ω} (h : ∀ E ∈ obs, ω ∈ E) : missFrac obs ω = 0 := by
  have : (obs.filter fun E => ω ∉ E) = [] :=
    List.filter_eq_nil_iff.mpr fun E hE => by simpa using h E hE
  unfold missFrac
  rw [this]
  simp

omit hobs in
/-- **Started from the prior, the mean weights converge to the restricted prior**, whose readout
is the posterior (`World.restrictedPrior_readout`): worlds consistent with all observations keep
their prior weight, and the mean weight of every other world tends to zero. -/
theorem dataTrainer_prior_mean_converges (𝔔 : QueryFamily Ω) {κ : ℚ} (hκ : 0 < κ ∧ κ ≤ 1)
    (hne : obs ≠ []) {m : ℕ} (hm : 0 < m) (ω : Ω) {ε : ℚ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t ≥ T,
      |((dataTrainer 𝔔 κ obs m (FinDist.pure 𝔚.priorWeights)).paramLaw t).expect (fun w => w ω) -
        𝔚.restrictedPrior (dataEvent obs) ω| < ε := by
  by_cases hω : ω ∈ dataEvent obs
  · refine ⟨0, fun t _ => ?_⟩
    rw [dataTrainer_mean 𝔔 κ hne m _ t ω, missFrac_eq_zero (mem_dataEvent.mp hω),
      FinDist.expect_pure]
    simp [World.restrictedPrior, hω, World.priorWeights, hε]
  · have hex : ∃ E ∈ obs, ω ∉ E := by
      rw [mem_dataEvent] at hω
      by_contra hcon
      exact hω fun E hE => by_contra fun hE' => hcon ⟨E, hE, hE'⟩
    obtain ⟨T, hT⟩ := dataTrainer_mean_converges 𝔔 hκ hm (FinDist.pure 𝔚.priorWeights) hex hε
    refine ⟨T, fun t ht => ?_⟩
    have := hT t ht
    simpa [World.restrictedPrior, hω] using this

end World

section WorldPlus

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {V : Type*} (𝔚 : World Ω V)

/-- **Req. 5.4⁺ for minibatch SGD on observed data**, when the observations are determined by
the past variables other than the model variables. -/
theorem dataTrainer_req54Plus {obs : List (Finset Ω)}
    (hobs : ∀ E ∈ obs, 𝔚.forgetModel.PastDetermined E) (𝔔 : QueryFamily Ω) (κ : ℚ) (m : ℕ) :
    Req54Plus 𝔚 (fullBrier 𝔚 (dataEvent obs) 𝔔)
      (dataTrainer 𝔔 κ obs m (FinDist.pure 𝔚.priorWeights)) :=
  dataTrainer_req54 𝔚.forgetModel hobs 𝔔 κ m

end WorldPlus

end Tier0
