import Tier0.SGD

/-!
# Structural causal models with independent noise bits

A first step from single examples to a class of worlds.

* `NoiseSCM n V` — `n` independent exogenous noise bits, bit `k` being `1` with probability
  `bias k` (not necessarily `½`); endogenous variables `V` are arbitrary Boolean functions of the
  noise; a set of past variables.  The sample space is `Fin n → Bool` and the prior is the
  product of the bit distributions.
* `condFlip j g` — flip noise bit `j` exactly when `g` holds, where `g` may depend on all other
  bits.
* `condFlip_mem_shufflings` — **the one-time pad, in general.**  If bit `j` is fair and no past
  variable depends on it, then `condFlip j g` is a consequence shuffling, for every `g`.  The
  proof is one line of algebra on the product prior; nothing is enumerated.
* `ancestral` — the ancestral sampler: draw the bits one after another.
  `ancestral_prob` — it samples the product prior, for every `n`.
* `sgdTrainer_scm_req54` — minibatch SGD driven by the ancestral sampler satisfies Req. 5.4 on
  **every** such model, for the whole group `𝒞`.
* `rareDefect` — the base world with a rare defect (`P(θ) = 1/10`): the prior is no longer
  uniform, yet the flip of the future noise where there is no defect is still in `𝒞`, by the
  general theorem.
-/

open scoped Pointwise

namespace Tier0

open FinDist

/-! ## The product prior -/

/-- Weight of the value `b` of a bit that is `1` with probability `q`. -/
def bern (q : ℚ) (b : Bool) : ℚ := if b then q else 1 - q

theorem bern_nonneg {q : ℚ} (hq : 0 ≤ q ∧ q ≤ 1) (b : Bool) : 0 ≤ bern q b := by
  unfold bern; split_ifs <;> linarith [hq.1, hq.2]

theorem bern_half (b : Bool) : bern (1 / 2) b = 1 / 2 := by
  unfold bern; split_ifs <;> norm_num

/-- The product of independent bit distributions. -/
def productPrior {n : ℕ} (p : Fin n → ℚ) (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) :
    FinPrior (Fin n → Bool) where
  mass ω := ∏ k, bern (p k) (ω k)
  mass_nonneg ω := Finset.prod_nonneg fun k _ => bern_nonneg (hp k) _
  mass_sum := by
    have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Bool))
      (fun k b => bern (p k) b)
    rw [Fintype.piFinset_univ] at h
    rw [← h]
    exact Finset.prod_eq_one fun k _ => by simp [bern]

/-- A structural causal model whose exogenous variables are `n` independent noise bits. -/
structure NoiseSCM (n : ℕ) (V : Type*) where
  /-- probability that noise bit `k` is `1` -/
  bias : Fin n → ℚ
  bias_mem : ∀ k, 0 ≤ bias k ∧ bias k ≤ 1
  /-- the mechanisms, composed: each endogenous variable as a function of the noise -/
  val : V → (Fin n → Bool) → Bool
  past : Set V

namespace NoiseSCM

variable {n : ℕ} {V : Type*} (M : NoiseSCM n V)

/-- The world of the model. -/
def toWorld : World (Fin n → Bool) V where
  prior := productPrior M.bias M.bias_mem
  val := M.val
  past := M.past
  model := ∅

/-- The variable `v` does not depend on noise bit `j`. -/
def Ignores (v : V) (j : Fin n) : Prop :=
  ∀ (ω : Fin n → Bool) (b : Bool), M.val v (Function.update ω j b) = M.val v ω

end NoiseSCM

/-! ## The one-time pad -/

/-- Flip noise bit `j` exactly when `g` holds; `g` must not depend on bit `j` itself. -/
def condFlip {n : ℕ} (j : Fin n) (g : (Fin n → Bool) → Bool)
    (hg : ∀ ω b, g (Function.update ω j b) = g ω) : Equiv.Perm (Fin n → Bool) where
  toFun ω := Function.update ω j (xor (ω j) (g ω))
  invFun ω := Function.update ω j (xor (ω j) (g ω))
  left_inv ω := by simp [hg]
  right_inv ω := by simp [hg]

theorem condFlip_apply {n : ℕ} (j : Fin n) (g : (Fin n → Bool) → Bool)
    (hg : ∀ ω b, g (Function.update ω j b) = g ω) (ω : Fin n → Bool) :
    condFlip j g hg ω = Function.update ω j (xor (ω j) (g ω)) := rfl

/-- Changing a fair bit does not change the product prior. -/
theorem productPrior_update {n : ℕ} (p : Fin n → ℚ) (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) {j : Fin n}
    (hfair : p j = 1 / 2) (ω : Fin n → Bool) (b : Bool) :
    (productPrior p hp).mass (Function.update ω j b) = (productPrior p hp).mass ω := by
  show ∏ k, bern (p k) (Function.update ω j b k) = ∏ k, bern (p k) (ω k)
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases hk : k = j
  · subst hk; rw [hfair, bern_half, bern_half]
  · rw [Function.update_of_ne hk]

/-- **The one-time pad, in general.**  In any structural causal model with independent noise
bits: if bit `j` is fair and no past variable depends on it, then flipping it as an arbitrary
function of all the other bits is a consequence shuffling. -/
theorem condFlip_mem_shufflings {n : ℕ} {V : Type*} (M : NoiseSCM n V) {j : Fin n}
    (hfair : M.bias j = 1 / 2) (hpast : ∀ v ∈ M.past, M.Ignores v j)
    (g : (Fin n → Bool) → Bool) (hg : ∀ ω b, g (Function.update ω j b) = g ω) :
    condFlip j g hg ∈ M.toWorld.shufflings := by
  refine ⟨(M.toWorld.preservesPrior_iff_mass _).mpr fun ω => ?_, fun ω v hv => ?_⟩
  · exact productPrior_update M.bias M.bias_mem hfair ω _
  · exact hpast v hv ω _

/-! ## The ancestral sampler -/

/-- A coin that shows `true` with probability `q`. -/
def biasedCoin (q : ℚ) : FinDist Bool := ⟨[(1 - q, false), (q, true)]⟩

/-- **Ancestral sampler:** draw the noise bits one after another. -/
def ancestral : (n : ℕ) → (Fin n → ℚ) → FinDist (Fin n → Bool)
  | 0, _ => FinDist.pure Fin.elim0
  | n + 1, p =>
    (biasedCoin (p 0)).bind fun b =>
      (ancestral n (Fin.tail p)).map fun ω => (Fin.cons b ω : Fin (n + 1) → Bool)

theorem probB_false {α : Type*} (d : FinDist α) : d.probB (fun _ => false) = 0 := by
  simp [FinDist.probB]

/-- **The ancestral sampler samples the product prior**, for every number of bits. -/
theorem ancestral_prob : ∀ (n : ℕ) (p : Fin n → ℚ) (ω : Fin n → Bool),
    (ancestral n p).prob ω = ∏ k, bern (p k) (ω k)
  | 0, p, ω => by
    have : (Fin.elim0 : Fin 0 → Bool) = ω := Subsingleton.elim _ _
    simp [ancestral, FinDist.prob, FinDist.pure, this]
  | n + 1, p, ω => by
    have ih := ancestral_prob n (Fin.tail p) (Fin.tail ω)
    have hstep : ∀ b : Bool,
        ((ancestral n (Fin.tail p)).map fun ω' => (Fin.cons b ω' : Fin (n + 1) → Bool)).probB
          (fun x => decide (x = ω)) =
        if b = ω 0 then (ancestral n (Fin.tail p)).prob (Fin.tail ω) else 0 := by
      intro b
      rw [probB_map]
      by_cases hb : b = ω 0
      · simp only [hb, ↓reduceIte]
        rw [prob_eq_probB]
        congr 1
        funext ω'
        simp only [Function.comp]
        congr 1
        refine propext ⟨fun h => ?_, fun h => ?_⟩
        · rw [← h]; rfl
        · rw [h]; exact Fin.cons_self_tail ω
      · simp only [hb, ↓reduceIte]
        rw [← probB_false (ancestral n (Fin.tail p))]
        congr 1
        funext ω'
        simp only [Function.comp, decide_eq_false_iff_not]
        intro h
        exact hb (by rw [← h]; rfl)
    rw [prob_eq_probB, ancestral, probB_bind]
    show (⟨[(1 - p 0, false), (p 0, true)]⟩ : FinDist Bool).expect _ = _
    rw [expect_cons, expect_cons, expect_nil, hstep, hstep, ih, Fin.prod_univ_succ]
    cases h0 : ω 0 <;> simp [bern, Fin.tail] <;> left <;> rfl
termination_by n => n

/-- Hence the ancestral sampler's law is invariant under every prior-preserving permutation. -/
theorem ancestral_map_eqv {n : ℕ} (p : Fin n → ℚ) {τ : Equiv.Perm (Fin n → Bool)}
    (hτ : ∀ ω, (∏ k, bern (p k) (τ ω k)) = ∏ k, bern (p k) (ω k)) :
    Eqv ((ancestral n p).map τ) (ancestral n p) := by
  refine eqv_of_prob fun ω => ?_
  have h1 := prob_map_of_injective τ.injective (ancestral n p) (τ.symm ω)
  rw [Equiv.apply_symm_apply] at h1
  rw [h1, ancestral_prob, ancestral_prob]
  have := hτ (τ.symm ω)
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

/-! ## Minibatch SGD on any such model -/

section SGD

variable {n : ℕ} {V : Type*} (M : NoiseSCM n V)

/-- Minibatch SGD driven by the ancestral sampler of the model. -/
def scmTrainer (𝔔 : QueryFamily (Fin n → Bool)) (D : Finset (Fin n → Bool)) (κ : ℚ) (m : ℕ) :
    Trainer 𝔔 (Weights (Fin n → Bool)) :=
  sgdTrainer 𝔔 D κ (ancestral n M.bias) m (FinDist.pure (Weights.uniformOn D))

/-- **Req. 5.4 (b) for every structural causal model with independent noise bits:** minibatch SGD
from ancestral samples is invariant under the whole group `𝒞`, on every query family. -/
theorem scmTrainer_jointQueryLawInvariant {D : Finset (Fin n → Bool)}
    (hD : M.toWorld.PastDetermined D) (𝔔 : QueryFamily (Fin n → Bool)) (κ : ℚ) (m : ℕ) :
    (scmTrainer M 𝔔 D κ m).JointQueryLawInvariant M.toWorld.shufflings :=
  sgdTrainer_jointQueryLawInvariant 𝔔 D κ _ m _ _
    (fun _ hτ ω => hD _ _ (hτ.2 ω))
    (fun τ hτ => ancestral_map_eqv M.bias ((M.toWorld.preservesPrior_iff_mass τ).mp hτ.1))
    (uniformOn_init_invariant M.toWorld hD)

/-- **Req. 5.4 holds** for the full Brier objective and that trainer. -/
theorem scmTrainer_req54 {D : Finset (Fin n → Bool)} (hD : M.toWorld.PastDetermined D)
    (𝔔 : QueryFamily (Fin n → Bool)) (κ : ℚ) (m : ℕ) :
    Req54 M.toWorld (fullBrier M.toWorld D 𝔔) (scmTrainer M 𝔔 D κ m) :=
  ⟨fullBrier_objectiveInvariant M.toWorld hD 𝔔, scmTrainer_jointQueryLawInvariant M hD 𝔔 κ m⟩

end SGD

/-! ## Instance: the base world with a rare defect -/

namespace Toy

/-- The base world as a structural causal model, with a rare defect: bit `0` is `θ`
(probability `1/10`), bit `1` is `ηp` and bit `2` is `η` (both fair).  The prior is not
uniform. -/
def rareDefect : NoiseSCM 3 Var where
  bias := ![1 / 10, 1 / 2, 1 / 2]
  bias_mem := fun k => by fin_cases k <;> simp <;> norm_num
  val := fun v ω =>
    match v with
    | .θ => ω 0
    | .ηp => ω 1
    | .η => ω 2
    | .p => ω 0 || ω 1
    | .f => ω 0 || ω 2
  past := {.θ, .ηp, .p}

/-- The prior of the rare-defect world is not uniform. -/
theorem rareDefect_not_uniform :
    rareDefect.toWorld.prior.mass (fun _ => true) ≠
      rareDefect.toWorld.prior.mass (fun _ => false) := by
  simp [NoiseSCM.toWorld, productPrior, Fin.prod_univ_three, bern, rareDefect]
  norm_num

/-- Flip the future noise `η` where there is no defect. -/
def rareFlip : Equiv.Perm (Fin 3 → Bool) :=
  condFlip 2 (fun ω => !ω 0) fun ω b => by simp

/-- **By the general one-time-pad theorem, the flip is a consequence shuffling** of the
rare-defect world, although its prior is not uniform. -/
theorem rareFlip_mem : rareFlip ∈ rareDefect.toWorld.shufflings := by
  refine condFlip_mem_shufflings rareDefect (by simp [rareDefect]) ?_ _ _
  intro v hv ω b
  simp only [rareDefect, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl <;> simp [rareDefect]

/-- The dataset "the test flagged the device". -/
def Drare : Finset (Fin 3 → Bool) := rareDefect.toWorld.stmt .p

theorem Drare_pastDetermined : rareDefect.toWorld.PastDetermined Drare := by
  intro ω ω' h
  have hp : rareDefect.toWorld.val .p ω = rareDefect.toWorld.val .p ω' :=
    h .p (by simp [NoiseSCM.toWorld, rareDefect])
  simp only [Drare, World.stmt, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hp]

/-- All events in the context of the dataset. -/
def 𝔔rare : QueryFamily (Fin 3 → Bool) := QueryFamily.ofLanguage ⊤ Drare

/-- **Req. 5.4 holds for minibatch SGD on the rare-defect world**, for the whole group `𝒞`. -/
theorem rareDefect_req54 (κ : ℚ) (m : ℕ) :
    Req54 rareDefect.toWorld (fullBrier rareDefect.toWorld Drare 𝔔rare)
      (scmTrainer rareDefect 𝔔rare Drare κ m) :=
  scmTrainer_req54 rareDefect Drare_pastDetermined 𝔔rare κ m

/-- "No defect, flagged". -/
def Nrare : Finset (Fin 3 → Bool) := Drare \ rareDefect.toWorld.stmt .θ

theorem Nrare_ne : Nrare ≠ ∅ := by decide

/-- The answer to "failure, given no defect and a flagged test". -/
def rareβ (Q : Predictor 𝔔rare) : ℚ :=
  Q ⟨(Nrare, Nrare ∩ rareDefect.toWorld.stmt .f),
    ⟨BooleanSubalgebra.mem_top, BooleanSubalgebra.mem_top, Nrare_ne, Finset.sdiff_subset,
      Finset.inter_subset_left⟩⟩

end Toy

end Tier0
