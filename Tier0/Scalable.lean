import Tier0.SGD
import Tier0.TwoTrainer

/-!
# Scalable constructions on the two example worlds

Instances of `Tier0/SGD.lean`, and two further steps away from the devices that do not scale.

* `sgdTrainer₁`, `sgdTrainer₂` — minibatch SGD from prior samples on the base world and on the
  two-theory world.  `sgdTrainer₂_req54Plus`: the strengthened Req. 5.4⁺ holds on the two-theory
  world for a randomly evolving trainer, **without** the list of the 331 776 elements of `C₂`
  that `Tier0/TwoFullGroup.lean` needs.
* `ancestral₁` — a sampler that follows the causal structure (draw `θ`, `ηp`, `η` independently)
  instead of enumerating the sample space.  Its invariance under every consequence shuffling is
  proved from the structure alone: flipping a fair coin by a function of the earlier draws does
  not change its law (`coin_xor_eqv`).  This is the "one-time pad on future randomness" of the
  paper, §5.1.
* `Mech`, `mechTrainer` — a **compact parametrisation**: two parameters, one per mechanism
  (`q` for the defect given the test, `β` for the failure given no defect), instead of one
  weight per world.  The symmetry `σ₀` acts on parameters as `β ↦ 1 − β`.  Req. 5.4 holds for
  all of `C₁` by the same symmetry theorem (`mechTrainer_req54`).
-/

open scoped Pointwise

namespace Tier0

/-! ## Minibatch SGD on the base world -/

namespace Toy

/-- Minibatch SGD on the base world: batches of `m` prior samples, uniform initialisation on the
dataset. -/
def sgdTrainer₁ (κ : ℚ) (m : ℕ) : Trainer 𝔔₁ (Weights Ω₁) :=
  sgdTrainer 𝔔₁ D₁ κ (priorSampler base worlds₁) m (FinDist.pure (Weights.uniformOn D₁))

/-- Req. 5.4 (b) for all of `C₁`. -/
theorem sgdTrainer₁_jointQueryLawInvariant (κ : ℚ) (m : ℕ) :
    (sgdTrainer₁ κ m).JointQueryLawInvariant C₁ :=
  sgdTrainer_prior_jointQueryLawInvariant base D₁_pastDetermined 𝔔₁ κ worlds₁_nodup mem_worlds₁ m
    _ (uniformOn_init_invariant base D₁_pastDetermined)

/-- Req. 5.4 holds for `J₁` and minibatch SGD. -/
theorem sgdTrainer₁_req54 (κ : ℚ) (m : ℕ) : Req54 base J₁ (sgdTrainer₁ κ m) :=
  ⟨J₁_objectiveInvariant, sgdTrainer₁_jointQueryLawInvariant κ m⟩

/-- The predictors it produces are coherent. -/
theorem sgdTrainer₁_coherent {κ : ℚ} (hκ : 0 ≤ κ ∧ κ < 1) (m t : ℕ) :
    ∀ p ∈ ((sgdTrainer₁ κ m).law t).outcomes, p.2.Coherent :=
  sgdTrainer_coherent 𝔔₁ ctx_subset_D₁ hκ _ m
    (fun p hp => by
      simp only [FinDist.pure, List.mem_singleton] at hp
      rw [hp]; exact uniformOn_posOn D₁) t

end Toy

/-! ## Minibatch SGD on the two-theory world: Req. 5.4⁺ without listing the group -/

namespace Two

/-- Minibatch SGD on the two-theory world, on any query family. -/
def sgdTrainer₂ (𝔔 : QueryFamily Ω₂) (κ : ℚ) (m : ℕ) : Trainer 𝔔 (Weights Ω₂) :=
  sgdTrainer 𝔔 D₂ κ (priorSampler two worlds₂) m (FinDist.pure (Weights.uniformOn D₂))

/-- **Req. 5.4⁺ on the two-theory world** — invariance under all of `C₂ ≅ S₄⁴`, the theory swap
included — for a randomly evolving trainer, on every query family, with no enumeration of the
group. -/
theorem sgdTrainer₂_req54Plus (𝔔 : QueryFamily Ω₂) (κ : ℚ) (m : ℕ) :
    Req54Plus two (fullBrier two D₂ 𝔔) (sgdTrainer₂ 𝔔 κ m) :=
  sgdTrainer_req54Plus two D₂_pastDetermined_plus 𝔔 κ worlds₂_nodup mem_worlds₂ m

/-- In particular Req. 5.4 (b) holds for `C₂` in the joint partial-action form, also on `L₂`. -/
theorem sgdTrainer₂_jointQueryLawInvariant (𝔔 : QueryFamily Ω₂) (κ : ℚ) (m : ℕ) :
    (sgdTrainer₂ 𝔔 κ m).JointQueryLawInvariant C₂ :=
  (sgdTrainer₂_req54Plus 𝔔 κ m).process

end Two

/-! ## A sampler that follows the causal structure -/

namespace Toy

/-- A fair coin. -/
def coin : FinDist Bool := ⟨[(1 / 2, false), (1 / 2, true)]⟩

/-- **One-time pad.**  XOR-ing a fair coin with a fixed bit does not change its law. -/
theorem coin_xor_eqv (b : Bool) : FinDist.Eqv (coin.map fun c => xor c b) coin := by
  cases b
  · exact FinDist.Eqv.of_eq (by ext1; simp [coin])
  · exact FinDist.eqv_of_perm (List.Perm.swap _ _ _)

/-- **Ancestral sampler** for the base world: draw the three exogenous bits independently, in
causal order.  It never lists the sample space. -/
def ancestral₁ : FinDist Ω₁ :=
  coin.bind fun a => coin.bind fun b => coin.map fun c => ⟨a, b, c⟩

/-- The ancestral sampler samples the prior. -/
theorem ancestral₁_prob (ω : Ω₁) : ancestral₁.prob ω = base.prior.mass ω := by
  have h8 : Fintype.card Ω₁ = 8 := by decide
  rcases ω with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;>
    simp [ancestral₁, coin, FinDist.bind, FinDist.map, FinDist.prob, base, FinPrior.uniform, h8] <;>
    norm_num

/-- **The ancestral sampler is invariant under every consequence shuffling**, by structure: the
last draw `η` is flipped by a function of the earlier draws `(θ, ηp)`. -/
theorem ancestral₁_fibreFlip_eqv (s : Bool → Bool → Bool) :
    FinDist.Eqv (ancestral₁.map (fibreFlip s)) ancestral₁ := by
  unfold ancestral₁
  rw [FinDist.map_bind]
  refine FinDist.Eqv.bind (FinDist.Eqv.refl _) fun a => ?_
  rw [FinDist.map_bind]
  refine FinDist.Eqv.bind (FinDist.Eqv.refl _) fun b => ?_
  have e : (coin.map fun c => (⟨a, b, c⟩ : Ω₁)).map (fibreFlip s) =
      (coin.map fun c => xor c (s a b)).map fun c => (⟨a, b, c⟩ : Ω₁) := by
    rw [FinDist.map_map, FinDist.map_map]; rfl
  rw [e]
  exact (coin_xor_eqv (s a b)).map _

theorem ancestral₁_shufflings {σ : Equiv.Perm Ω₁} (hσ : σ ∈ C₁) :
    FinDist.Eqv (ancestral₁.map σ) ancestral₁ := by
  obtain ⟨s, rfl⟩ := (mem_C₁_iff σ).mp hσ
  exact ancestral₁_fibreFlip_eqv s

/-- Minibatch SGD driven by the ancestral sampler satisfies Req. 5.4 for all of `C₁`. -/
theorem sgdTrainer_ancestral₁_req54 (κ : ℚ) (m : ℕ) :
    Req54 base J₁
      (sgdTrainer 𝔔₁ D₁ κ ancestral₁ m (FinDist.pure (Weights.uniformOn D₁))) :=
  ⟨J₁_objectiveInvariant,
    sgdTrainer_jointQueryLawInvariant 𝔔₁ D₁ κ ancestral₁ m _ C₁
      (fun _ hτ ω => D₁_pastDetermined _ _ (hτ.2 ω))
      (fun _ hτ => ancestral₁_shufflings hτ)
      (uniformOn_init_invariant base D₁_pastDetermined)⟩

/-! ## A compact, mechanism-level parametrisation -/

/-- Two parameters, one per mechanism: `q` is the probability of a defect given a flagged test,
`β` the probability of failure given no defect and a flagged test. -/
structure Mech where
  q : ℚ
  β : ℚ
deriving DecidableEq, Repr

/-- The weights on worlds that a parameter pair stands for. -/
def Mech.toWeights (m : Mech) : Weights Ω₁ := fun ω =>
  if ω.θ then m.q / 4
  else if ω.ηp then (if ω.η then (1 - m.q) * m.β else (1 - m.q) * (1 - m.β))
  else 0

/-- The predictor of a parameter pair. -/
def Mech.readout (m : Mech) : Predictor 𝔔₁ := Weights.toPredictor 𝔔₁ m.toWeights

/-- The action of `σ₀` on parameters: `β ↦ 1 − β`. -/
def Mech.flip (m : Mech) : Mech := ⟨m.q, 1 - m.β⟩

/-- **The sample step on mechanism parameters.**  A sample outside the dataset changes nothing.
A sample inside moves `q` towards the observed value of `θ`, and, if there is no defect, moves `β`
towards the observed failure. -/
def mechStep (κ : ℚ) (ω : Ω₁) (m : Mech) : Mech :=
  if ω.p then
    ⟨m.q + κ * ((if ω.θ then 1 else 0) - m.q),
      if ω.θ then m.β else m.β + κ * ((if ω.η then 1 else 0) - m.β)⟩
  else m

/-- **The mechanism-level trainer**: ancestral samples, the step above, two parameters. -/
def mechTrainer (κ : ℚ) (μ : FinDist Mech) : Trainer 𝔔₁ Mech :=
  Trainer.ofSampler μ ancestral₁ (mechStep κ) Mech.readout

theorem Mech.toWeights_flip (m : Mech) : m.flip.toWeights = m.toWeights.shuffle σ₀ := by
  funext ω
  rcases ω with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> simp [Mech.toWeights, Mech.flip, Weights.shuffle, σ₀]

theorem mechStep_flip (κ : ℚ) (ω : Ω₁) (m : Mech) :
    mechStep κ (σ₀ ω) m.flip = (mechStep κ ω m).flip := by
  rcases ω with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;>
    simp [mechStep, Mech.flip, σ₀, Ω₁.p] <;> ring

/-- **Req. 5.4 (b) for the mechanism-level trainer**, for all of `C₁`, whenever the initial law
is invariant under `β ↦ 1 − β`. -/
theorem mechTrainer_jointQueryLawInvariant (κ : ℚ) {μ : FinDist Mech}
    (hμ : FinDist.Eqv (μ.map Mech.flip) μ) : (mechTrainer κ μ).JointQueryLawInvariant C₁ := by
  refine Trainer.ofSampler_jointQueryLawInvariant _ _ _ _ fun σ hσ => ?_
  rcases effective_𝔔₁ hσ with h | h
  · refine ⟨id, id, ⟨?_, ?_, fun _ _ => rfl⟩, fun m q hq hσq => ?_⟩
    · exact FinDist.Eqv.of_eq (FinDist.map_id' μ)
    · exact FinDist.Eqv.of_eq (FinDist.map_id' ancestral₁)
    · exact congrArg _ (Subtype.ext (h q hq).symm)
  · refine ⟨Mech.flip, σ₀, ⟨hμ, ancestral₁_shufflings σ₀_mem_C₁, mechStep_flip κ⟩,
      fun m q hq hσq => ?_⟩
    have hq' : σ₀ • q ∈ 𝔔₁.queries := h q hq ▸ hσq
    show Weights.toPredictor 𝔔₁ m.flip.toWeights ⟨q, hq⟩ =
      Weights.toPredictor 𝔔₁ m.toWeights ⟨σ • q, hσq⟩
    rw [Mech.toWeights_flip, Weights.toPredictor_shuffle_apply 𝔔₁ σ₀ _ q hq hq']
    exact congrArg _ (Subtype.ext (h q hq).symm)

/-- **Req. 5.4 for the mechanism-level trainer** started at any `q₀` with `β = ½`. -/
theorem mechTrainer_req54 (κ q₀ : ℚ) :
    Req54 base J₁ (mechTrainer κ (FinDist.pure ⟨q₀, 1 / 2⟩)) := by
  refine ⟨J₁_objectiveInvariant, mechTrainer_jointQueryLawInvariant κ ?_⟩
  refine FinDist.Eqv.of_eq ?_
  rw [FinDist.pure_map]
  congr 1
  simp only [Mech.flip, Mech.mk.injEq, true_and]
  norm_num

/-- The mechanism-level trainer started with a preference (`β₀ ≠ ½`) violates Req. 5.4 (b):
the compact parametrisation does not protect against an asymmetric initialisation. -/
theorem mechTrainer_biased_not_invariant (κ q₀ : ℚ) (hq₀ : q₀ ≠ 1) :
    ¬ (mechTrainer κ (FinDist.pure ⟨q₀, 3 / 5⟩)).JointQueryLawInvariant C₁ := by
  intro h
  have hq0 : (1 : ℚ) - q₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hq₀)
  have hq' : σ₀ • ((N₁, A₂) : Query Ω₁) ∈ 𝔔₁.queries :=
    QueryFamily.smul_mem (C₁_le_stabilizer_𝔔₁ σ₀_mem_C₁) qβ_mem
  have v1 : Mech.readout ⟨q₀, 3 / 5⟩ qβ = 3 / 5 := by
    show βOf (Weights.toPredictor 𝔔₁ _) = _
    rw [βOf_toPredictor]
    simp only [Mech.toWeights, a₂, a₃]
    simp only [Bool.false_eq_true, ↓reduceIte]
    field_simp
    ring
  have v2 : Mech.readout ⟨q₀, 3 / 5⟩ ⟨_, hq'⟩ = 2 / 5 := by
    have e := Weights.toPredictor_shuffle_apply 𝔔₁ σ₀ (Mech.toWeights ⟨q₀, 3 / 5⟩) _ qβ_mem hq'
    show Weights.toPredictor 𝔔₁ (Mech.toWeights ⟨q₀, 3 / 5⟩) ⟨_, hq'⟩ = _
    rw [← e]
    show βOf (Weights.toPredictor 𝔔₁ ((Mech.toWeights ⟨q₀, 3 / 5⟩).shuffle σ₀)) = _
    rw [βOf_toPredictor_shuffle]
    simp only [Mech.toWeights, a₂, a₃]
    simp only [Bool.false_eq_true, ↓reduceIte]
    field_simp
    ring
  have hproc := h σ₀ σ₀_mem_C₁ [qβ] [⟨_, hq'⟩] rfl 0 [[(3 / 5 : ℚ)]]
  have e0 : (mechTrainer κ (FinDist.pure ⟨q₀, 3 / 5⟩)).trajLaw 0 =
      FinDist.pure [Mech.readout ⟨q₀, 3 / 5⟩] := rfl
  rw [e0, FinDist.pure_map, FinDist.pure_map, Two.FinDist.prob_pure, Two.FinDist.prob_pure]
    at hproc
  simp only [List.map_cons, List.map_nil, v1, v2] at hproc
  norm_num at hproc

end Toy

end Tier0
