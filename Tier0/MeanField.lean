import Tier0.SCM

/-!
# A class of compact models: product-form predictors

`Weights` has one parameter per world, `2^n` of them for `n` noise bits.  The product-form
(mean-field) model has one parameter per noise bit: `θ k` is the predicted probability that
bit `k` is `1`, and the predicted weight of a world is the product of the bit weights.  This
file answers, for that class, the question that decides whether the lifting lemma applies:
*which shufflings are realised by a map on parameters?*

* `mfWeights_flipParam` — an **unconditional** flip of a set `S` of bits is realised on
  parameters by `θ k ↦ 1 − θ k` for `k ∈ S`.
* `condFlip_not_realised` — a **conditional** flip (flip bit `1` when bit `0` is set) is not
  realised by any map on parameters: its effect on the weights leaves the product family.
* `mfTrainer_jointQueryLawInvariant` — the sample-based trainer on the product model satisfies
  Req. 5.4 (b) for every shuffling that acts *on the queries* like an unconditional flip of fair
  bits, provided the initial law is invariant under the corresponding parameter flip.

So a compact model covers a shuffling when the query language cannot tell it from one the
model realises.  `mfRare_jointQueryLawInvariant` is an instance: on the language
`⟨θ, p, f⟩` of the rare-defect world, the conditional flip "flip `η` where there is no defect"
acts like the unconditional flip of `η`, so the three-parameter trainer is invariant under it.
-/

open scoped Pointwise

namespace Tier0

open FinDist

variable {n : ℕ}

/-- Parameters of the product-form model: one number per noise bit. -/
abbrev MFParam (n : ℕ) := Fin n → ℚ

/-- The weights a parameter vector stands for: the product of the bit weights. -/
def mfWeights (θ : MFParam n) : Weights (Fin n → Bool) := fun ω => ∏ k, bern (θ k) (ω k)

/-- The predictor of a parameter vector. -/
def mfReadout (𝔔 : QueryFamily (Fin n → Bool)) (θ : MFParam n) : Predictor 𝔔 :=
  Weights.toPredictor 𝔔 (mfWeights θ)

/-- Flip the bits in `S`, unconditionally. -/
def bitFlip (S : Finset (Fin n)) : Equiv.Perm (Fin n → Bool) where
  toFun ω := fun k => xor (ω k) (decide (k ∈ S))
  invFun ω := fun k => xor (ω k) (decide (k ∈ S))
  left_inv ω := by funext k; simp
  right_inv ω := by funext k; simp

theorem bitFlip_apply (S : Finset (Fin n)) (ω : Fin n → Bool) (k : Fin n) :
    bitFlip S ω k = xor (ω k) (decide (k ∈ S)) := rfl

/-- The action of `bitFlip S` on parameters: `θ k ↦ 1 − θ k` for `k ∈ S`. -/
def flipParam (S : Finset (Fin n)) (θ : MFParam n) : MFParam n :=
  fun k => if k ∈ S then 1 - θ k else θ k

theorem bern_one_sub (q : ℚ) (b : Bool) : bern (1 - q) b = bern q (!b) := by
  cases b <;> simp [bern]

/-- **Unconditional flips are realised on parameters.** -/
theorem mfWeights_flipParam (S : Finset (Fin n)) (θ : MFParam n) :
    mfWeights (flipParam S θ) = (mfWeights θ).shuffle (bitFlip S) := by
  funext ω
  show ∏ k, bern (flipParam S θ k) (ω k) = ∏ k, bern (θ k) (bitFlip S ω k)
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases hk : k ∈ S
  · simp [flipParam, bitFlip_apply, hk, bern_one_sub]
  · simp [flipParam, bitFlip_apply, hk]

/-- An unconditional flip of fair bits preserves the product prior. -/
theorem productPrior_bitFlip (p : Fin n → ℚ) {S : Finset (Fin n)} (hS : ∀ k ∈ S, p k = 1 / 2)
    (ω : Fin n → Bool) : (∏ k, bern (p k) (bitFlip S ω k)) = ∏ k, bern (p k) (ω k) := by
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases hk : k ∈ S
  · rw [hS k hk, bern_half, bern_half]
  · simp [bitFlip_apply, hk]

/-! ## The sample step on product parameters -/

/-- **The sample step.**  A sample outside the dataset changes nothing; a sample inside moves
each `θ k` a step of size `κ` towards the observed value of bit `k`. -/
def mfStep (D : Finset (Fin n → Bool)) (κ : ℚ) (ω : Fin n → Bool) (θ : MFParam n) : MFParam n :=
  if ω ∈ D then fun k => θ k + κ * ((if ω k then 1 else 0) - θ k) else θ

/-- The step is equivariant jointly in the sample and the parameters. -/
theorem mfStep_flip {S : Finset (Fin n)} {D : Finset (Fin n → Bool)}
    (hD : ∀ ω, bitFlip S ω ∈ D ↔ ω ∈ D) (κ : ℚ) (ω : Fin n → Bool) (θ : MFParam n) :
    mfStep D κ (bitFlip S ω) (flipParam S θ) = flipParam S (mfStep D κ ω θ) := by
  unfold mfStep
  by_cases h : ω ∈ D
  · simp only [h, (hD ω).mpr h, ↓reduceIte]
    funext k
    by_cases hk : k ∈ S
    · cases hω : ω k <;> simp [flipParam, bitFlip_apply, hk, hω] <;> ring
    · simp [flipParam, bitFlip_apply, hk]
  · simp only [h, mt (hD ω).mp h, ↓reduceIte]

/-- **The trainer on the product model**: ancestral samples, the step above, `n` parameters. -/
def mfTrainer {V : Type*} (M : NoiseSCM n V) (𝔔 : QueryFamily (Fin n → Bool))
    (D : Finset (Fin n → Bool)) (κ : ℚ) (μ : FinDist (MFParam n)) : Trainer 𝔔 (MFParam n) :=
  Trainer.ofSampler μ (ancestral n M.bias) (mfStep D κ) (mfReadout 𝔔)

/-- **Req. 5.4 (b) for the product model.**  Suppose every `σ ∈ G` acts on the queries like the
unconditional flip of some set `S` of fair bits that preserves the dataset, and the initial law
is invariant under the corresponding parameter flip.  Then the trainer is invariant under `G`,
in the joint partial-action form. -/
theorem mfTrainer_jointQueryLawInvariant {V : Type*} (M : NoiseSCM n V)
    (𝔔 : QueryFamily (Fin n → Bool)) (D : Finset (Fin n → Bool)) (κ : ℚ)
    (μ : FinDist (MFParam n)) (G : Subgroup (Equiv.Perm (Fin n → Bool)))
    (hG : ∀ σ ∈ G, ∃ S : Finset (Fin n), (∀ k ∈ S, M.bias k = 1 / 2) ∧
      (∀ ω, bitFlip S ω ∈ D ↔ ω ∈ D) ∧ Eqv (μ.map (flipParam S)) μ ∧
      ∀ q ∈ 𝔔.queries, σ • q ∈ 𝔔.queries → σ • q = bitFlip S • q) :
    (mfTrainer M 𝔔 D κ μ).JointQueryLawInvariant G := by
  refine Trainer.ofSampler_jointQueryLawInvariant _ _ _ _ fun σ hσ => ?_
  obtain ⟨S, hfair, hD, hμ, hq⟩ := hG σ hσ
  refine ⟨flipParam S, bitFlip S,
    ⟨hμ, ancestral_map_eqv M.bias (productPrior_bitFlip M.bias hfair), mfStep_flip hD κ⟩, ?_⟩
  intro θ q hq' hσq
  have e : σ • q = bitFlip S • q := hq q hq' hσq
  have hmem : bitFlip S • q ∈ 𝔔.queries := e ▸ hσq
  show Weights.toPredictor 𝔔 (mfWeights (flipParam S θ)) ⟨q, hq'⟩ =
    Weights.toPredictor 𝔔 (mfWeights θ) ⟨σ • q, hσq⟩
  rw [mfWeights_flipParam, Weights.toPredictor_shuffle_apply 𝔔 (bitFlip S) _ q hq' hmem]
  exact congrArg _ (Subtype.ext e.symm)

/-! ## Conditional flips are not realised -/

/-- Flip bit `1` exactly when bit `0` is set. -/
def condFlip₂ : Equiv.Perm (Fin 2 → Bool) :=
  condFlip 1 (fun ω => ω 0) fun ω b => by simp

/-- **A conditional flip is not realised on the parameters of the product model.**  For the
parameters `(½, ¼)`, the weights after the flip are not the weights of any parameter vector. -/
theorem condFlip_not_realised :
    ∃ θ : MFParam 2, ∀ θ' : MFParam 2, mfWeights θ' ≠ (mfWeights θ).shuffle condFlip₂ := by
  refine ⟨![1 / 2, 1 / 4], fun θ' h => ?_⟩
  have e00 := congrFun h ![false, false]
  have e01 := congrFun h ![false, true]
  have e11 := congrFun h ![true, true]
  simp [mfWeights, Weights.shuffle, condFlip₂, condFlip_apply, Fin.prod_univ_two, bern,
    Function.update] at e00 e01 e11
  have ha : 1 - θ' 0 = 1 / 2 := by
    have : (1 - θ' 0) * (1 - θ' 1) + (1 - θ' 0) * θ' 1 = 1 - θ' 0 := by ring
    linarith
  have hb : θ' 1 = 1 / 4 := by
    rw [ha] at e01
    linarith
  rw [hb] at e11
  have : θ' 0 = 1 / 2 := by linarith
  rw [this] at e11
  norm_num at e11

/-! ## Instance: three parameters for the rare-defect world -/

namespace Toy

/-- The language generated by `θ`, `p`, `f` on the rare-defect world. -/
def Lrare : Language (Fin 3 → Bool) := rareDefect.toWorld.language {.θ, .p, .f}

/-- Its queries in the context of the dataset. -/
def 𝔔rareL : QueryFamily (Fin 3 → Bool) := QueryFamily.ofLanguage Lrare Drare

theorem mem_Lrare_iff (x : Finset (Fin 3 → Bool)) :
    x ∈ Lrare ↔ ∀ ω ω' : Fin 3 → Bool, ω 0 = ω' 0 → (ω 0 || ω 1) = (ω' 0 || ω' 1) →
      (ω 0 || ω 2) = (ω' 0 || ω' 2) → (ω ∈ x ↔ ω' ∈ x) := by
  rw [Lrare, rareDefect.toWorld.mem_language_iff (Set.toFinite _)]
  constructor
  · intro h ω ω' h1 h2 h3
    refine h ω ω' fun v hv => ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
  · intro h ω ω' hv
    exact h ω ω' (hv .θ (by simp)) (hv .p (by simp)) (hv .f (by simp))

/-- On statements of `Lrare`, the conditional flip "flip `η` where there is no defect" acts like
the unconditional flip of `η`: where there is a defect, the device fails whatever `η` is. -/
theorem rareFlip_smul_eq {x : Finset (Fin 3 → Bool)} (hx : x ∈ Lrare) :
    rareFlip • x = bitFlip ({2} : Finset (Fin 3)) • x := by
  ext ω
  rw [← Finset.inv_smul_mem_iff, ← Finset.inv_smul_mem_iff]
  show rareFlip ω ∈ x ↔ bitFlip ({2} : Finset (Fin 3)) ω ∈ x
  refine (mem_Lrare_iff x).mp hx _ _ ?_ ?_ ?_
  · simp [rareFlip, condFlip_apply, bitFlip_apply]
  · simp [rareFlip, condFlip_apply, bitFlip_apply]
  · cases h0 : ω 0 <;> simp [rareFlip, condFlip_apply, bitFlip_apply, h0]

theorem rareFlip_query_eq : ∀ q ∈ 𝔔rareL.queries, rareFlip • q = bitFlip ({2} : Finset (Fin 3)) • q :=
  fun _ hq => Prod.ext (rareFlip_smul_eq hq.1) (rareFlip_smul_eq hq.2.1)

theorem bitFlip_two_mem_Drare (ω : Fin 3 → Bool) : bitFlip ({2} : Finset (Fin 3)) ω ∈ Drare ↔ ω ∈ Drare := by
  simp [Drare, World.stmt, NoiseSCM.toWorld, rareDefect, bitFlip_apply]

theorem rareFlip_mul_self : rareFlip * rareFlip = 1 := by
  ext ω k
  simp [rareFlip, condFlip_apply]

/-- The powers of the flip are the identity and the flip. -/
theorem mem_zpowers_rareFlip {σ : Equiv.Perm (Fin 3 → Bool)}
    (h : σ ∈ Subgroup.zpowers rareFlip) : σ = 1 ∨ σ = rareFlip := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp h
  rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · left
    rw [← two_mul, zpow_mul, zpow_two, rareFlip_mul_self, one_zpow]
  · right
    rw [zpow_add, zpow_mul, zpow_two, rareFlip_mul_self, one_zpow, one_mul, zpow_one]

/-- The three-parameter trainer on the rare-defect world. -/
def mfRare (κ : ℚ) (θ₀ : MFParam 3) : Trainer 𝔔rareL (MFParam 3) :=
  mfTrainer rareDefect 𝔔rareL Drare κ (FinDist.pure θ₀)

/-- **Req. 5.4 (b) with three parameters.**  Started with `θ₀ 2 = ½` (no initial opinion about
the future noise), the product-model trainer on the rare-defect world is invariant under the
conditional flip, although that flip is not realised on its parameters: on the language
`⟨θ, p, f⟩` it cannot be told from the unconditional one. -/
theorem mfRare_jointQueryLawInvariant (κ : ℚ) {θ₀ : MFParam 3} (h : θ₀ 2 = 1 / 2) :
    (mfRare κ θ₀).JointQueryLawInvariant (Subgroup.zpowers rareFlip) := by
  refine mfTrainer_jointQueryLawInvariant rareDefect 𝔔rareL Drare κ _ _ fun σ hσ => ?_
  rcases mem_zpowers_rareFlip hσ with rfl | rfl
  · refine ⟨∅, by simp, fun ω => ?_, ?_, fun q _ _ => ?_⟩
    · have : bitFlip (∅ : Finset (Fin 3)) ω = ω := by funext k; simp [bitFlip_apply]
      rw [this]
    · have : flipParam (∅ : Finset (Fin 3)) = id := by funext θ k; simp [flipParam]
      rw [this]
      exact Eqv.of_eq (FinDist.map_id' _)
    · have : bitFlip (∅ : Finset (Fin 3)) = 1 := by ext ω k; simp [bitFlip_apply]
      rw [this]
  · refine ⟨({2} : Finset (Fin 3)), fun k hk => ?_, bitFlip_two_mem_Drare, ?_, fun q hq _ => rareFlip_query_eq q hq⟩
    · rw [Finset.mem_singleton.mp hk]; simp [rareDefect]
    · rw [FinDist.pure_map]
      have : flipParam ({2} : Finset (Fin 3)) θ₀ = θ₀ := by
        funext k
        by_cases hk : k = 2
        · subst hk; simp [flipParam, h]; norm_num
        · simp [flipParam, hk]
      rw [this]
      exact Eqv.refl _

theorem stmt_mem_Lrare {v : Var} (hv : v ∈ ({.θ, .p, .f} : Set Var)) :
    rareDefect.toWorld.stmt v ∈ Lrare := BooleanSubalgebra.subset_closure ⟨v, hv, rfl⟩

theorem Nrare_mem_Lrare : Nrare ∈ Lrare :=
  BooleanSubalgebra.sdiff_mem (stmt_mem_Lrare (by simp)) (stmt_mem_Lrare (by simp))

/-- The answer to "failure, given no defect and a flagged test", on the language `⟨θ, p, f⟩`. -/
def rareβL (Q : Predictor 𝔔rareL) : ℚ :=
  Q ⟨(Nrare, Nrare ∩ rareDefect.toWorld.stmt .f),
    ⟨Nrare_mem_Lrare, BooleanSubalgebra.inf_mem Nrare_mem_Lrare (stmt_mem_Lrare (by simp)),
      Nrare_ne, Finset.sdiff_subset, Finset.inter_subset_left⟩⟩

end Toy

end Tier0
