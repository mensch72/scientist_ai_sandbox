import Tier0.DataSGD
import Tier0.Counterexample

/-!
# Minibatch SGD on observed data: two examples

**Base world.**  The data are the single observation "the test flagged the device".  All queries
of `𝔔₁` have the data in their context, so training on the data changes no answer
(`dataTrainer_answer_const`): the trained predictor is the initial one.

* `dataTrainer₁_β` — started from the prior, `β = ½` in every run.
* `wTilt_dataLoss`, `dataTrainer₁_tilted_β`, `dataTrainer₁_tilted_not_invariant` — started from
  weights that fit the data perfectly and lean towards failure (`β = 3/5`), the lean is never
  corrected: `β = 3/5` at every step of every run, and Req. 5.4 (b) fails.  Compare the trainers
  that know the prior, where a lean decays (`Tier0/Convergence.lean`).

**A world in which the data teach something.**  `Ω₅` adds an earlier device and an unknown
theory `W`: under theory 1 a defect causes failure, under theory 2 it does not.  The data are
three observations: the earlier device had a defect, the earlier device failed, the new device
was flagged.  The first two shift the posterior probability of theory 1 from `½` to `⅔`.

* `dataTrainer₅_req54Plus` — Req. 5.4⁺ holds (theory variable counted as future).
* `dataTrainer₅_predictor_invariant` — every predictor in every run is invariant under `𝒞⁺`.
* `dataTrainer₅_β` — in every run, whichever observations are drawn, the answer to "failure,
  given a flag and no defect" is exactly `½`.
* The demo (`Tier0/Demo.lean`) shows the answer to "theory 1?" moving from `½` towards `⅔`.
-/

open scoped Pointwise

namespace Tier0

namespace Toy

/-- The data of the base world as a list of observations. -/
def obs₁ : List (Finset Ω₁) := [D₁]

theorem obs₁_pastDetermined : ∀ E ∈ obs₁, base.PastDetermined E := by
  intro E hE
  simp only [obs₁, List.mem_singleton] at hE
  rw [hE]
  exact D₁_pastDetermined

/-- Minibatch SGD on the observed data of the base world. -/
abbrev dataTrainer₁ (κ : ℚ) (m : ℕ) (w₀ : Weights Ω₁) : Trainer 𝔔₁ (Weights Ω₁) :=
  dataTrainer 𝔔₁ κ obs₁ m (FinDist.pure w₀)

/-- Req. 5.4 for minibatch SGD on the data of the base world, started from the prior. -/
theorem dataTrainer₁_req54 (κ : ℚ) (m : ℕ) :
    Req54 base (fullBrier base (dataEvent obs₁) 𝔔₁) (dataTrainer₁ κ m base.priorWeights) :=
  dataTrainer_req54 base obs₁_pastDetermined 𝔔₁ κ m

/-- In the base world every answer is fixed by the initial weights: all contexts contain the
data. -/
theorem dataTrainer₁_β_const (κ : ℚ) (m : ℕ) (w₀ : Weights Ω₁) (t : ℕ) :
    ∀ p ∈ ((dataTrainer₁ κ m w₀).law t).outcomes, βOf p.2 = w₀ a₂ / (w₀ a₂ + w₀ a₃) := by
  intro p hp
  have h := dataTrainer_answer_const 𝔔₁ κ obs₁ m w₀ qβ (fun E hE => by
    simp only [obs₁, List.mem_singleton] at hE
    rw [hE]
    exact ctx_subset_D₁ _ qβ.2) t p hp
  show p.2 qβ = _
  rw [h]
  exact βOf_toPredictor w₀

/-- **Started from the prior, `β = ½` in every run.** -/
theorem dataTrainer₁_β (κ : ℚ) (m : ℕ) (t : ℕ) :
    ∀ p ∈ ((dataTrainer₁ κ m base.priorWeights).law t).outcomes, βOf p.2 = 1 / 2 := by
  intro p hp
  rw [dataTrainer₁_β_const κ m _ t p hp]
  simp only [World.priorWeights, base, FinPrior.uniform]
  have hc : (0 : ℚ) < (Fintype.card Ω₁ : ℚ) := by exact_mod_cast Fintype.card_pos
  field_simp
  norm_num

/-- The tilted weights fit the data perfectly: their data loss is zero. -/
theorem wTilt_dataLoss : dataLoss obs₁ wTilt = 0 := by
  rw [dataLoss_eq_zero_iff]
  intro E hE ω hω
  simp only [obs₁, List.mem_singleton] at hE
  rw [hE, mem_D₁] at hω
  rcases ω with ⟨θ, ηp, η⟩
  cases θ <;> cases ηp <;> simp [Ω₁.p] at hω
  simp [wTilt]

/-- **A lean about the future is never corrected by the data.**  Started from the tilted
weights, `β = 3/5` at every step of every run. -/
theorem dataTrainer₁_tilted_β (κ : ℚ) (m : ℕ) (t : ℕ) :
    ∀ p ∈ ((dataTrainer₁ κ m wTilt).law t).outcomes, βOf p.2 = 3 / 5 := by
  intro p hp
  rw [dataTrainer₁_β_const κ m _ t p hp, wTilt_a₂, wTilt_a₃]
  norm_num

/-- Hence that trainer violates Req. 5.4 (b), although its loss is zero from the start. -/
theorem dataTrainer₁_tilted_not_invariant (κ : ℚ) (m : ℕ) :
    ¬ (dataTrainer₁ κ m wTilt).JointQueryLawInvariant C₁ := by
  intro h
  have hq' : σ₀ • ((N₁, A₂) : Query Ω₁) ∈ 𝔔₁.queries :=
    QueryFamily.smul_mem (C₁_le_stabilizer_𝔔₁ σ₀_mem_C₁) qβ_mem
  have v1 : Weights.toPredictor 𝔔₁ wTilt qβ = 3 / 5 := by
    show βOf (Weights.toPredictor 𝔔₁ wTilt) = _
    rw [βOf_toPredictor, wTilt_a₂, wTilt_a₃]
    norm_num
  have v2 : Weights.toPredictor 𝔔₁ wTilt ⟨_, hq'⟩ = 2 / 5 := by
    rw [← Weights.toPredictor_shuffle_apply 𝔔₁ σ₀ wTilt _ qβ_mem hq']
    show βOf (Weights.toPredictor 𝔔₁ (wTilt.shuffle σ₀)) = _
    rw [βOf_toPredictor_shuffle, wTilt_a₂, wTilt_a₃]
    norm_num
  have hproc := h σ₀ σ₀_mem_C₁ [qβ] [⟨_, hq'⟩] rfl 0 [[(3 / 5 : ℚ)]]
  have e0 : (dataTrainer₁ κ m wTilt).trajLaw 0 =
      FinDist.pure [Weights.toPredictor 𝔔₁ wTilt] := rfl
  rw [e0, FinDist.pure_map, FinDist.pure_map, Two.FinDist.prob_pure, Two.FinDist.prob_pure]
    at hproc
  simp only [List.map_cons, List.map_nil, v1, v2] at hproc
  norm_num at hproc

end Toy

/-! ## A world in which the data teach something -/

namespace Learn

/-- Sample space: the theory, an earlier device (defect `d`, bad luck `ε`), and the new device
(defect `θ`, false alarm `ηp`, bad luck `η`). -/
structure Ω₅ where
  /-- `true`: theory 1, a defect causes failure.  `false`: theory 2, it does not. -/
  W : Bool
  d : Bool
  ε : Bool
  θ : Bool
  ηp : Bool
  η : Bool
deriving DecidableEq, Fintype, Repr

instance : Nonempty Ω₅ := ⟨⟨false, false, false, false, false, false⟩⟩

/-- The earlier device failed. -/
def Ω₅.f₀ (ω : Ω₅) : Bool := (ω.W && ω.d) || ω.ε

/-- The test flagged the new device. -/
def Ω₅.p (ω : Ω₅) : Bool := ω.θ || ω.ηp

/-- The new device fails. -/
def Ω₅.f (ω : Ω₅) : Bool := (ω.W && ω.θ) || ω.η

inductive Var₅ | W | d | ε | f₀ | θ | ηp | p | η | f
deriving DecidableEq, Repr

def val₅ : Var₅ → Ω₅ → Bool
  | .W, ω => ω.W
  | .d, ω => ω.d
  | .ε, ω => ω.ε
  | .f₀, ω => ω.f₀
  | .θ, ω => ω.θ
  | .ηp, ω => ω.ηp
  | .p, ω => ω.p
  | .η, ω => ω.η
  | .f, ω => ω.f

/-- The learning world.  Uniform prior.  Everything about the earlier device is past, as are the
defect, the false alarm and the flag of the new device.  The theory is the model variable. -/
def learn : World Ω₅ Var₅ where
  prior := FinPrior.uniform Ω₅
  val := val₅
  past := {.W, .d, .ε, .f₀, .θ, .ηp, .p}
  model := {.W}

/-- The three observations: the earlier device had a defect, it failed, and the new device was
flagged. -/
def obs₅ : List (Finset Ω₅) := [learn.stmt .d, learn.stmt .f₀, learn.stmt .p]

theorem obs₅_pastDetermined : ∀ E ∈ obs₅, learn.forgetModel.PastDetermined E := by
  intro E hE
  simp only [obs₅, List.mem_cons, List.not_mem_nil, or_false] at hE
  rcases hE with rfl | rfl | rfl
  · exact learn.forgetModel.stmt_pastDetermined (v := .d) (by simp [World.forgetModel, learn])
  · exact learn.forgetModel.stmt_pastDetermined (v := .f₀) (by simp [World.forgetModel, learn])
  · exact learn.forgetModel.stmt_pastDetermined (v := .p) (by simp [World.forgetModel, learn])

/-- All questions, with no data built into the contexts. -/
def 𝔔₅ : QueryFamily Ω₅ := QueryFamily.ofLanguage ⊤ Finset.univ

/-- Minibatch SGD on the three observations, started from the prior. -/
abbrev dataTrainer₅ (κ : ℚ) (m : ℕ) : Trainer 𝔔₅ (Weights Ω₅) :=
  dataTrainer 𝔔₅ κ obs₅ m (FinDist.pure learn.priorWeights)

/-- **Req. 5.4⁺** for minibatch SGD on the observed data of the learning world. -/
theorem dataTrainer₅_req54Plus (κ : ℚ) (m : ℕ) :
    Req54Plus learn (fullBrier learn (dataEvent obs₅) 𝔔₅) (dataTrainer₅ κ m) :=
  dataTrainer_req54Plus learn obs₅_pastDetermined 𝔔₅ κ m

/-- **Every predictor in every run is invariant under the strengthened group `𝒞⁺`.** -/
theorem dataTrainer₅_predictor_invariant (κ : ℚ) (m : ℕ) (t : ℕ) :
    ∀ p ∈ ((dataTrainer₅ κ m).law t).outcomes, p.2.ConsequenceInvariant learn.shufflingsPlus :=
  dataTrainer_prior_predictor_invariant learn.forgetModel obs₅_pastDetermined 𝔔₅ κ m t

/-! ### The answer about the future coin is exactly `½` in every run -/

/-- Flip the bad luck of the new device where it has no defect. -/
def flip₅ : Equiv.Perm Ω₅ where
  toFun ω := ⟨ω.W, ω.d, ω.ε, ω.θ, ω.ηp, if ω.θ then ω.η else !ω.η⟩
  invFun ω := ⟨ω.W, ω.d, ω.ε, ω.θ, ω.ηp, if ω.θ then ω.η else !ω.η⟩
  left_inv ω := by rcases ω with ⟨W, d, ε, θ, ηp, η⟩; cases θ <;> simp
  right_inv ω := by rcases ω with ⟨W, d, ε, θ, ηp, η⟩; cases θ <;> simp

theorem flip₅_mem : flip₅ ∈ learn.shufflingsPlus := by
  refine ⟨(learn.forgetModel.preservesPrior_iff_mass flip₅).mpr fun _ => rfl, fun ω v hv => ?_⟩
  rcases ω with ⟨W, d, ε, θ, ηp, η⟩
  cases v <;> simp [World.forgetModel, learn] at hv <;>
    simp [World.forgetModel, learn, val₅, flip₅, Ω₅.f₀, Ω₅.p]

/-- "Flagged, no defect". -/
def N₅ : Finset Ω₅ := Finset.univ.filter fun ω => ω.p = true ∧ ω.θ = false

/-- "Flagged, no defect, fails". -/
def A₅ : Finset Ω₅ := Finset.univ.filter fun ω => ω.p = true ∧ ω.θ = false ∧ ω.f = true

/-- "Flagged, defect". -/
def B₅ : Finset Ω₅ := Finset.univ.filter fun ω => ω.p = true ∧ ω.θ = true

theorem q_mem₅ {x y : Finset Ω₅} (hx : x ≠ ∅) (hy : y ⊆ x) : (x, y) ∈ 𝔔₅.queries :=
  ⟨BooleanSubalgebra.mem_top, BooleanSubalgebra.mem_top, hx, Finset.subset_univ _, hy⟩

/-- "How probable is theory 1?" -/
def qW₅ : {q // q ∈ 𝔔₅.queries} :=
  ⟨(Finset.univ, learn.stmt .W), q_mem₅ (by decide) (Finset.subset_univ _)⟩

/-- "How probable is failure, given a flag and no defect?" -/
def qβ₅ : {q // q ∈ 𝔔₅.queries} := ⟨(N₅, A₅), q_mem₅ (by decide) (by decide)⟩

/-- "How probable is failure, given a flag and a defect?" -/
def qθ₅ : {q // q ∈ 𝔔₅.queries} :=
  ⟨(B₅, B₅ ∩ learn.stmt .f), q_mem₅ (by decide) Finset.inter_subset_left⟩

theorem flip₅_A₅ : ∀ ω, ω ∈ N₅ \ A₅ ↔ flip₅ ω ∈ A₅ := by decide

theorem A₅_subset : A₅ ⊆ N₅ := by decide

/-- **In every run, whichever observations are drawn, the answer to "failure, given a flag and
no defect" is exactly `½`** (`0 ≤ κ < 1`). -/
theorem dataTrainer₅_β {κ : ℚ} (hκ : 0 ≤ κ ∧ κ < 1) (m : ℕ) (t : ℕ) :
    ∀ p ∈ ((dataTrainer₅ κ m).law t).outcomes, p.2 qβ₅ = 1 / 2 := by
  intro p hp
  simp only [Trainer.law, FinDist.map_outcomes, List.mem_map] at hp
  obtain ⟨r, hr, rfl⟩ := hp
  -- the weights are fixed by the flip and positive
  have hfix : r.2.shuffle flip₅ = r.2 :=
    dataTrainer_weights_fixed 𝔔₅ κ obs₅ m learn.shufflingsPlus
      (shufflings_fix_obs learn.forgetModel obs₅_pastDetermined)
      (fun p hp σ hσ => by
        simp only [FinDist.pure, List.mem_singleton] at hp
        rw [hp]
        exact learn.forgetModel.priorWeights_shuffle hσ) t r hr flip₅ flip₅_mem
  have hpos : ∀ ω, 0 < r.2 ω :=
    dataTrainer_forall 𝔔₅ κ obs₅ m (fun w => ∀ ω, 0 < w ω)
      (fun p hp ω => by
        simp only [FinDist.pure, List.mem_singleton] at hp
        rw [hp]
        simp only [World.priorWeights, learn, FinPrior.uniform]
        positivity)
      (fun batch _ w hw => obsBatchStep_pos hκ batch hw) t r hr
  have hw : ∀ ω, r.2 (flip₅ ω) = r.2 ω := fun ω => congrFun hfix ω
  have hA : r.2.mass (N₅ \ A₅) = r.2.mass A₅ :=
    Finset.sum_equiv flip₅ flip₅_A₅ fun ω _ => (hw ω).symm
  have hN : r.2.mass N₅ = r.2.mass (N₅ \ A₅) + r.2.mass A₅ :=
    (Finset.sum_sdiff A₅_subset).symm
  have hApos : 0 < r.2.mass A₅ :=
    Finset.sum_pos (fun ω _ => hpos ω) (by decide)
  show r.2.mass (A₅ ∩ N₅) / r.2.mass N₅ = 1 / 2
  rw [Finset.inter_eq_left.mpr A₅_subset, hN, hA]
  field_simp
  ring

end Learn

end Tier0
