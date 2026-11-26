import Tier0.BaseTrainer

/-!
# Counterexamples: Req. 5.4 (a) holds, (b) fails (deliverable 4)

Both trainers below optimise the same invariant objective `J₁` as the construction.

* `tiltedInitTrainer` — the same equivariant update, but the initialisation puts weight `2/3` on a
  weight vector with `β = 3/5` and `1/3` on its `σ₀`-image with `β = 2/5`.  The update condition of
  Def. 5.2, read literally (`Trainer.StepInvariant`), holds; the initial law is not invariant, and
  the law of `β_t` stays tilted forever.  So the trajectory law is not invariant.
* `tiltedStepTrainer` — a symmetric initialisation, but the update uses a larger step size on worlds
  with `f = 1` than on worlds with `f = 0`.  The update condition of Def. 5.2 fails.
-/

open scoped Pointwise

/-! ## Helper lemmas: two-point distributions and two-point deterministic trainers -/

namespace Tier0

namespace FinDist

variable {α : Type*}

/-- Point probabilities of a two-point distribution. -/
theorem prob_pair [DecidableEq α] (a b : ℚ) (x y z : α) :
    (⟨[(a, x), (b, y)]⟩ : FinDist α).prob z =
      (if x = z then a else 0) + (if y = z then b else 0) := by
  rw [prob_eq_probB, probB_cons, probB_cons, probB_nil]
  simp

/-- Event probabilities of a two-point distribution. -/
theorem probOf_pair (a b : ℚ) (x y : α) (S : α → Prop) [DecidablePred S] :
    (⟨[(a, x), (b, y)]⟩ : FinDist α).probOf S =
      (if S x then a else 0) + (if S y then b else 0) := by
  rw [probOf_eq_probB, probB_cons, probB_cons, probB_nil]
  simp

theorem prob_pair_left [DecidableEq α] (a b : ℚ) {x y : α} (h : x ≠ y) :
    (⟨[(a, x), (b, y)]⟩ : FinDist α).prob x = a := by
  rw [prob_pair, ite_eq_left rfl, ite_eq_right h.symm, add_zero]

theorem prob_pair_right [DecidableEq α] (a b : ℚ) {x y : α} (h : x ≠ y) :
    (⟨[(a, x), (b, y)]⟩ : FinDist α).prob y = b := by
  rw [prob_pair, ite_eq_right h, ite_eq_left rfl, zero_add]

/-- An outcome of positive probability under a two-point distribution is one of the two points. -/
theorem eq_or_eq_of_prob_pair_pos [DecidableEq α] {a b : ℚ} {x y z : α}
    (h : 0 < (⟨[(a, x), (b, y)]⟩ : FinDist α).prob z) : z = x ∨ z = y := by
  by_contra hne
  rw [not_or] at hne
  rw [prob_pair, ite_eq_right (Ne.symm hne.1), ite_eq_right (Ne.symm hne.2), add_zero] at h
  exact lt_irrefl _ h

end FinDist

namespace Trainer

variable {Ω : Type*} [DecidableEq Ω] {𝔔 : QueryFamily Ω} {Θ : Type*} {T : Trainer 𝔔 Θ}

/-- A deterministic step maps a two-point parameter law to a two-point parameter law. -/
theorem paramLaw_succ_of_pair {t : ℕ} {a b : ℚ} {x y : Θ} {U : Θ → Θ}
    (hstep : ∀ θ, T.step θ = FinDist.pure (U θ)) (h : T.paramLaw t = ⟨[(a, x), (b, y)]⟩) :
    T.paramLaw (t + 1) = ⟨[(a, U x), (b, U y)]⟩ := by
  rw [paramLaw, h]
  ext1
  simp [FinDist.bind, FinDist.pure, hstep]

/-- The predictor law of a two-point parameter law. -/
theorem law_of_paramLaw_pair {t : ℕ} {a b : ℚ} {x y : Θ}
    (h : T.paramLaw t = ⟨[(a, x), (b, y)]⟩) :
    T.law t = ⟨[(a, T.readout x), (b, T.readout y)]⟩ := by
  rw [law, h]
  rfl

/-- The law of `(Q_t, Q_{t+1})` for a two-point parameter law and a deterministic step. -/
theorem pairLaw_of_paramLaw_pair {t : ℕ} {a b : ℚ} {x y : Θ} {U : Θ → Θ}
    (hstep : ∀ θ, T.step θ = FinDist.pure (U θ)) (h : T.paramLaw t = ⟨[(a, x), (b, y)]⟩) :
    T.pairLaw t =
      ⟨[(a, (T.readout x, T.readout (U x))), (b, (T.readout y, T.readout (U y)))]⟩ := by
  rw [pairLaw, paramPairLaw, h]
  ext1
  simp [FinDist.bind, FinDist.pure, hstep]

/-- Transition probabilities out of the first point of a two-point law with deterministic
successors. -/
theorem transProb_pair_left {t : ℕ} {a b : ℚ} {A B A' B' : Predictor 𝔔}
    (hl : T.law t = ⟨[(a, A), (b, B)]⟩)
    (hp : T.pairLaw t = ⟨[(a, (A, A')), (b, (B, B'))]⟩)
    (ha : a ≠ 0) (hne : A ≠ B) (Q' : Predictor 𝔔) :
    T.transProb t A Q' = if A' = Q' then 1 else 0 := by
  have h1 : (T.pairLaw t).prob (A, Q') = if A' = Q' then a else 0 := by
    have hB : (B, B') ≠ (A, Q') := fun h => hne (congrArg Prod.fst h).symm
    rw [hp, FinDist.prob_pair, ite_eq_right hB, add_zero]
    by_cases h : A' = Q'
    · rw [ite_eq_left h, ite_eq_left (by rw [h])]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (congrArg Prod.snd h')]
  rw [transProb, h1, hl, FinDist.prob_pair_left _ _ hne]
  split_ifs
  · exact div_self ha
  · exact zero_div a

/-- Transition probabilities out of the second point of a two-point law with deterministic
successors. -/
theorem transProb_pair_right {t : ℕ} {a b : ℚ} {A B A' B' : Predictor 𝔔}
    (hl : T.law t = ⟨[(a, A), (b, B)]⟩)
    (hp : T.pairLaw t = ⟨[(a, (A, A')), (b, (B, B'))]⟩)
    (hb : b ≠ 0) (hne : A ≠ B) (Q' : Predictor 𝔔) :
    T.transProb t B Q' = if B' = Q' then 1 else 0 := by
  have h1 : (T.pairLaw t).prob (B, Q') = if B' = Q' then b else 0 := by
    have hA : (A, A') ≠ (B, Q') := fun h => hne (congrArg Prod.fst h)
    rw [hp, FinDist.prob_pair, ite_eq_right hA, zero_add]
    by_cases h : B' = Q'
    · rw [ite_eq_left h, ite_eq_left (by rw [h])]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (congrArg Prod.snd h')]
  rw [transProb, h1, hl, FinDist.prob_pair_right _ _ hne]
  split_ifs
  · exact div_self hb
  · exact zero_div b

/-- If the law of `Q_t` sits on two distinct points `A` and `g A`, with deterministic successors
`A'` and `g A'`, where `g` is an involution, then the transition probabilities are `g`-invariant
— whatever the two weights are. -/
theorem transProb_pair_involution {t : ℕ} {a b : ℚ} {A A' : Predictor 𝔔}
    {g : Predictor 𝔔 → Predictor 𝔔}
    (hl : T.law t = ⟨[(a, A), (b, g A)]⟩)
    (hp : T.pairLaw t = ⟨[(a, (A, A')), (b, (g A, g A'))]⟩)
    (ha : a ≠ 0) (hb : b ≠ 0) (hne : A ≠ g A) (hg : ∀ Q, g (g Q) = Q)
    {Q : Predictor 𝔔} (hQ : 0 < (T.law t).prob Q) (Q' : Predictor 𝔔) :
    T.transProb t (g Q) (g Q') = T.transProb t Q Q' := by
  have hinj : Function.Injective g := fun x y h => by rw [← hg x, h, hg]
  rw [hl] at hQ
  rcases FinDist.eq_or_eq_of_prob_pair_pos hQ with h | h
  · rw [h, transProb_pair_right hl hp hb hne, transProb_pair_left hl hp ha hne]
    exact if_congr hinj.eq_iff rfl rfl
  · rw [h, hg, transProb_pair_left hl hp ha hne, transProb_pair_right hl hp hb hne]
    have e : A' = g Q' ↔ g A' = Q' := ⟨fun h => by rw [h, hg], fun h => by rw [← h, hg]⟩
    exact if_congr e rfl rfl

end Trainer

end Tier0

namespace Tier0.Toy

local notation "rd" => Weights.toPredictor 𝔔₁

/-- A weight vector with `q = ½` and `β = 3/5`. -/
def wTilt : Weights Ω₁ := fun ω =>
  if ω.θ then 1 / 8 else if ω.ηp then (if ω.η then 3 / 10 else 1 / 5) else 0

/-! ## Helper lemmas on the base world -/

/-- `σ₀` as an element of the stabilizer of the query family `𝔔₁`. -/
def σ₀' : 𝔔₁.stabilizer := ⟨σ₀, C₁_le_stabilizer_𝔔₁ σ₀_mem_C₁⟩

/-- Reading out after shuffling the weights by `σ₀` is applying `σ₀` to the predictor. -/
theorem toPredictor_shuffle_σ₀ (w : Weights Ω₁) :
    rd (w.shuffle σ₀) = (rd w).shuffle σ₀' :=
  Weights.toPredictor_shuffle 𝔔₁ σ₀' w

/-- `σ₀` acts on predictors as an involution. -/
theorem shuffle_σ₀'_involutive (Q : Predictor 𝔔₁) : (Q.shuffle σ₀').shuffle σ₀' = Q := by
  ext q
  refine congrArg Q (Subtype.ext ?_)
  show σ₀ • σ₀ • q.1 = q.1
  rw [smul_smul, σ₀_mul_self, one_smul]

/-- Every element of `C₁` acts on predictors as the identity or as `σ₀`. -/
theorem shuffle_of_mem_C₁ {σ : 𝔔₁.stabilizer} (hσ : (σ : Equiv.Perm Ω₁) ∈ C₁) :
    (∀ Q : Predictor 𝔔₁, Q.shuffle σ = Q) ∨
      ∀ Q : Predictor 𝔔₁, Q.shuffle σ = Q.shuffle σ₀' := by
  rcases effective_𝔔₁ hσ with h | h
  · exact Or.inl fun Q => funext fun q => congrArg Q (Subtype.ext (h q.1 q.2))
  · exact Or.inr fun Q => funext fun q => congrArg Q (Subtype.ext (h q.1 q.2))

theorem wTilt_a₂ : wTilt a₂ = 3 / 10 := rfl

theorem wTilt_a₃ : wTilt a₃ = 1 / 5 := rfl

theorem a₂_mem_D₁ : a₂ ∈ D₁ := by decide

theorem a₃_mem_D₁ : a₃ ∈ D₁ := by decide

/-- The posterior point mass of every world in the dataset is `1/6`. -/
theorem posteriorMass_of_mem {ω : Ω₁} (hω : ω ∈ D₁) : base.posteriorMass D₁ ω = 1 / 6 := by
  have h8 : Fintype.card Ω₁ = 8 := by decide
  have h6 : D₁.card = 6 := by decide
  have hm : base.prior.mass ω = 1 / 8 := by
    show 1 / (Fintype.card Ω₁ : ℚ) = 1 / 8
    rw [h8]; norm_num
  unfold World.posteriorMass
  rw [ite_eq_left hω, base_prob, h6, hm]
  norm_num

/-- The weights are tilted towards `f = 1`: more weight on the world `a₂` than on `a₃`. -/
def Tilted (w : Weights Ω₁) : Prop := 0 < w a₃ ∧ w a₃ < w a₂

theorem wTilt_tilted : Tilted wTilt := by
  unfold Tilted
  rw [wTilt_a₂, wTilt_a₃]
  norm_num

/-- The Brier step preserves the tilt. -/
theorem brierStep_tilted {κ : ℚ} (hκ : 0 ≤ κ ∧ κ < 1) {w : Weights Ω₁} (hw : Tilted w) :
    Tilted (brierStep base D₁ κ w) := by
  have e : ∀ ω ∈ D₁, brierStep base D₁ κ w ω = (1 - κ) * w ω + κ * (1 / 6) := fun ω hω => by
    unfold brierStep
    rw [posteriorMass_of_mem hω]
    ring
  have h1 : 0 < 1 - κ := sub_pos.mpr hκ.2
  have h2 : 0 < (1 - κ) * w a₃ := mul_pos h1 hw.1
  have h3 : (1 - κ) * w a₃ < (1 - κ) * w a₂ := mul_lt_mul_of_pos_left hw.2 h1
  unfold Tilted
  rw [e a₂ a₂_mem_D₁, e a₃ a₃_mem_D₁]
  constructor <;> linarith [hκ.1]

/-- The tilt of `wTilt` survives any number of Brier steps. -/
theorem brierIter_tilted {κ : ℚ} (hκ : 0 ≤ κ ∧ κ < 1) (t : ℕ) :
    Tilted (brierIter base D₁ κ wTilt t) := by
  induction t with
  | zero => exact wTilt_tilted
  | succ t ih => rw [brierIter_succ]; exact brierStep_tilted hκ ih

theorem Tilted.half_lt_β {w : Weights Ω₁} (hw : Tilted w) : 1 / 2 < βOf (rd w) := by
  rw [βOf_toPredictor, lt_div_iff₀ (by linarith [hw.1, hw.2])]
  linarith [hw.1, hw.2]

theorem Tilted.β_shuffle_lt_half {w : Weights Ω₁} (hw : Tilted w) :
    βOf ((rd w).shuffle σ₀') < 1 / 2 := by
  rw [← toPredictor_shuffle_σ₀, βOf_toPredictor_shuffle, div_lt_iff₀ (by linarith [hw.1, hw.2])]
  linarith [hw.1, hw.2]

/-- The predictor of tilted weights is moved by `σ₀`. -/
theorem Tilted.toPredictor_ne {w : Weights Ω₁} (hw : Tilted w) :
    rd w ≠ (rd w).shuffle σ₀' := fun e => by
  have h1 := hw.half_lt_β
  have h2 := hw.β_shuffle_lt_half
  rw [← e] at h2
  linarith

/-- A law that puts weight `2/3` on `Q` and `1/3` on `σ₀ Q ≠ Q` is not invariant. -/
theorem not_lawInvariant_of_tilted {Θ : Type*} {T : Trainer 𝔔₁ Θ} {t : ℕ} {Q : Predictor 𝔔₁}
    (hl : T.law t = ⟨[(2 / 3, Q), (1 / 3, Q.shuffle σ₀')]⟩) (hne : Q ≠ Q.shuffle σ₀') :
    ¬ T.LawInvariant C₁ t := fun h => by
  have key := h σ₀' σ₀_mem_C₁ Q
  rw [hl, FinDist.prob_pair_right _ _ hne, FinDist.prob_pair_left _ _ hne] at key
  norm_num at key

/-! ## Counterexample A: tilted initialisation -/

/-- Same step and readout as `trainer₁`; initial law `2/3 · δ(wTilt) + 1/3 · δ(wTilt ∘ σ₀)`. -/
def tiltedInitTrainer (κ : ℚ) : Trainer 𝔔₁ (Weights Ω₁) where
  init := ⟨[(2 / 3, wTilt), (1 / 3, wTilt.shuffle σ₀)]⟩
  step := fun w => FinDist.pure (brierStep base D₁ κ w)
  readout := Weights.toPredictor 𝔔₁

theorem tiltedInitTrainer_isStochastic (κ : ℚ) : (tiltedInitTrainer κ).IsStochastic := by
  refine ⟨⟨fun p hp => ?_, ?_⟩, fun θ => FinDist.isProb_pure _⟩
  · simp only [tiltedInitTrainer, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num
  · simp only [FinDist.mass, tiltedInitTrainer, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    norm_num

/-- The parameter law at step `t` sits on the trained tilted weights and their `σ₀`-image, with
the initial weights `2/3` and `1/3`. -/
theorem tiltedInitTrainer_paramLaw (κ : ℚ) (t : ℕ) :
    (tiltedInitTrainer κ).paramLaw t =
      ⟨[(2 / 3, brierIter base D₁ κ wTilt t),
        (1 / 3, (brierIter base D₁ κ wTilt t).shuffle σ₀)]⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Trainer.paramLaw_succ_of_pair (U := brierStep base D₁ κ) (fun _ => rfl) ih,
      brierStep_shuffle base D₁_pastDetermined σ₀_mem_C₁, ← brierIter_succ]

/-- The law of `Q_t`: weight `2/3` on `Q` and `1/3` on `σ₀ Q`. -/
theorem tiltedInitTrainer_law (κ : ℚ) (t : ℕ) :
    (tiltedInitTrainer κ).law t =
      ⟨[(2 / 3, rd (brierIter base D₁ κ wTilt t)),
        (1 / 3, (rd (brierIter base D₁ κ wTilt t)).shuffle σ₀')]⟩ := by
  rw [Trainer.law_of_paramLaw_pair (tiltedInitTrainer_paramLaw κ t), ← toPredictor_shuffle_σ₀]
  rfl

/-- The law of `(Q_t, Q_{t+1})`. -/
theorem tiltedInitTrainer_pairLaw (κ : ℚ) (t : ℕ) :
    (tiltedInitTrainer κ).pairLaw t =
      ⟨[(2 / 3, (rd (brierIter base D₁ κ wTilt t), rd (brierIter base D₁ κ wTilt (t + 1)))),
        (1 / 3, ((rd (brierIter base D₁ κ wTilt t)).shuffle σ₀',
          (rd (brierIter base D₁ κ wTilt (t + 1))).shuffle σ₀'))]⟩ := by
  rw [Trainer.pairLaw_of_paramLaw_pair (U := brierStep base D₁ κ) (fun _ => rfl)
    (tiltedInitTrainer_paramLaw κ t), brierStep_shuffle base D₁_pastDetermined σ₀_mem_C₁,
    ← brierIter_succ, ← toPredictor_shuffle_σ₀, ← toPredictor_shuffle_σ₀]
  rfl

/-- The update is the same as that of the construction, which is equivariant
(`brierStep_shuffle`). -/
theorem tiltedInitTrainer_step (κ : ℚ) (μ₀ : FinDist (Weights Ω₁)) :
    (tiltedInitTrainer κ).step = (trainer₁ κ μ₀).step := rfl

/-- The update condition of Def. 5.2, as written, holds. -/
theorem tiltedInitTrainer_stepInvariant {κ : ℚ} (hκ : 0 ≤ κ ∧ κ < 1) :
    (tiltedInitTrainer κ).StepInvariant C₁ := by
  intro σ hσ t Q Q' hQ _
  rcases shuffle_of_mem_C₁ hσ with h | h
  · rw [h, h]
  · rw [h, h]
    exact Trainer.transProb_pair_involution (tiltedInitTrainer_law κ t)
      (tiltedInitTrainer_pairLaw κ t) (by norm_num) (by norm_num)
      (brierIter_tilted hκ t).toPredictor_ne shuffle_σ₀'_involutive hQ Q' 

/-- The initial law is not invariant. -/
theorem tiltedInitTrainer_not_initInvariant (κ : ℚ) :
    ¬ (tiltedInitTrainer κ).InitInvariant C₁ :=
  not_lawInvariant_of_tilted (tiltedInitTrainer_law κ 0) wTilt_tilted.toPredictor_ne

/-- At every step, `β_t > ½` with probability `2/3` and `β_t < ½` with probability `1/3`. -/
theorem tiltedInitTrainer_β_law {κ : ℚ} (hκ : 0 ≤ κ ∧ κ < 1) (t : ℕ) :
    (βLaw (tiltedInitTrainer κ) t).probOf (fun b => 1 / 2 < b) = 2 / 3 ∧
    (βLaw (tiltedInitTrainer κ) t).probOf (fun b => b < 1 / 2) = 1 / 3 := by
  have hT := brierIter_tilted hκ t
  have h1 := hT.half_lt_β
  have h2 := hT.β_shuffle_lt_half
  have e : βLaw (tiltedInitTrainer κ) t =
      ⟨[(2 / 3, βOf (rd (brierIter base D₁ κ wTilt t))),
        (1 / 3, βOf ((rd (brierIter base D₁ κ wTilt t)).shuffle σ₀'))]⟩ := by
    rw [βLaw, tiltedInitTrainer_law]
    rfl
  rw [e]
  constructor
  · rw [FinDist.probOf_pair, ite_eq_left h1, ite_eq_right (not_lt.mpr h2.le), add_zero]
  · rw [FinDist.probOf_pair, ite_eq_right (not_lt.mpr h1.le), ite_eq_left h2, zero_add]

/-- The law of `Q_t` is not invariant at any step. -/
theorem tiltedInitTrainer_not_lawInvariant {κ : ℚ} (hκ : 0 ≤ κ ∧ κ < 1) (t : ℕ) :
    ¬ (tiltedInitTrainer κ).LawInvariant C₁ t :=
  not_lawInvariant_of_tilted (tiltedInitTrainer_law κ t) (brierIter_tilted hκ t).toPredictor_ne

/-- The trajectory law is not invariant. -/
theorem tiltedInitTrainer_not_consequenceInvariant (κ : ℚ) :
    ¬ (tiltedInitTrainer κ).ConsequenceInvariant C₁ := fun h =>
  tiltedInitTrainer_not_initInvariant κ (h.initInvariant _)

/-- **Deliverable 4, version A.**  Req. 5.4 (a) holds and Req. 5.4 (b) fails — although the update
condition of Def. 5.2, read literally, holds. -/
theorem counterexample_tiltedInit (κ : ℚ) :
    ObjectiveInvariant C₁ J₁ ∧ ¬ (tiltedInitTrainer κ).JointQueryLawInvariant C₁ :=
  ⟨J₁_objectiveInvariant, fun h =>
    tiltedInitTrainer_not_consequenceInvariant κ h.consequenceInvariant⟩

/-! ## Counterexample B: tilted update -/

/-- A Brier step whose step size depends on the future outcome: `κ₁` on worlds with `f = 1`,
`κ₀` on worlds with `f = 0`. -/
def tiltedStep (κ₁ κ₀ : ℚ) (w : Weights Ω₁) : Weights Ω₁ :=
  fun ω => w ω - (if ω.f then κ₁ else κ₀) * (w ω - base.posteriorMass D₁ ω)

/-- Symmetric initialisation `½ · δ(wTilt) + ½ · δ(wTilt ∘ σ₀)`, tilted update with step sizes
`½` (where `f = 1`) and `¼` (where `f = 0`). -/
def tiltedStepTrainer : Trainer 𝔔₁ (Weights Ω₁) where
  init := symInit H₁ (FinDist.pure wTilt)
  step := fun w => FinDist.pure (tiltedStep (1 / 2) (1 / 4) w)
  readout := Weights.toPredictor 𝔔₁

theorem tiltedStepTrainer_isStochastic : tiltedStepTrainer.IsStochastic :=
  ⟨FinDist.IsProb.bind (FinDist.isProb_pure _) fun _ _ =>
      FinDist.isProb_uniform (by simp [H₁]),
    fun _ => FinDist.isProb_pure _⟩

/-- The initial law is invariant. -/
theorem tiltedStepTrainer_initInvariant : tiltedStepTrainer.InitInvariant C₁ :=
  trainer₁_lawInvariant 0 (FinDist.pure wTilt) 0

/-- The tilted step on the world `a₂` (where `f = 1`). -/
theorem tiltedStep_a₂ (κ₁ κ₀ : ℚ) (w : Weights Ω₁) :
    tiltedStep κ₁ κ₀ w a₂ = w a₂ - κ₁ * (w a₂ - 1 / 6) := by
  rw [← posteriorMass_of_mem a₂_mem_D₁]
  rfl

/-- The tilted step on the world `a₃` (where `f = 0`). -/
theorem tiltedStep_a₃ (κ₁ κ₀ : ℚ) (w : Weights Ω₁) :
    tiltedStep κ₁ κ₀ w a₃ = w a₃ - κ₀ * (w a₃ - 1 / 6) := by
  rw [← posteriorMass_of_mem a₃_mem_D₁]
  rfl

/-- `β` after one tilted step from `wTilt ∘ σ₀`. -/
theorem β_tiltedStep_shuffle :
    βOf (rd (tiltedStep (1 / 2) (1 / 4) (wTilt.shuffle σ₀))) = 11 / 27 := by
  have e2 : (wTilt.shuffle σ₀) a₂ = 1 / 5 := wTilt_a₃
  have e3 : (wTilt.shuffle σ₀) a₃ = 3 / 10 := wTilt_a₂
  rw [βOf_toPredictor, tiltedStep_a₂, tiltedStep_a₃, e2, e3]
  norm_num

/-- `β` of the `σ₀`-image of the predictor after one tilted step from `wTilt`. -/
theorem β_shuffle_tiltedStep :
    βOf ((rd (tiltedStep (1 / 2) (1 / 4) wTilt)).shuffle σ₀') = 23 / 51 := by
  rw [← toPredictor_shuffle_σ₀, βOf_toPredictor_shuffle, tiltedStep_a₂, tiltedStep_a₃, wTilt_a₂,
    wTilt_a₃]
  norm_num

/-- The tilted step is not equivariant, not even after readout. -/
theorem tiltedStep_not_equivariant :
    rd (tiltedStep (1 / 2) (1 / 4) (wTilt.shuffle σ₀)) ≠
      (rd (tiltedStep (1 / 2) (1 / 4) wTilt)).shuffle σ₀' := fun e => by
  have h := congrArg βOf e
  rw [β_tiltedStep_shuffle, β_shuffle_tiltedStep] at h
  norm_num at h

/-- The initial parameter law is `½ · δ(wTilt) + ½ · δ(wTilt ∘ σ₀)`. -/
theorem tiltedStepTrainer_paramLaw_zero :
    tiltedStepTrainer.paramLaw 0 = ⟨[(1 / 2, wTilt), (1 / 2, wTilt.shuffle σ₀)]⟩ := by
  have e : wTilt.shuffle 1 = wTilt := rfl
  show symInit H₁ (FinDist.pure wTilt) = _
  ext1
  simp [symInit, FinDist.bind, FinDist.pure, FinDist.uniform, H₁, e]

theorem tiltedStepTrainer_law_zero :
    tiltedStepTrainer.law 0 = ⟨[(1 / 2, rd wTilt), (1 / 2, (rd wTilt).shuffle σ₀')]⟩ := by
  rw [Trainer.law_of_paramLaw_pair tiltedStepTrainer_paramLaw_zero, ← toPredictor_shuffle_σ₀]
  rfl

theorem tiltedStepTrainer_pairLaw_zero :
    tiltedStepTrainer.pairLaw 0 =
      ⟨[(1 / 2, (rd wTilt, rd (tiltedStep (1 / 2) (1 / 4) wTilt))),
        (1 / 2, ((rd wTilt).shuffle σ₀',
          rd (tiltedStep (1 / 2) (1 / 4) (wTilt.shuffle σ₀))))]⟩ := by
  rw [Trainer.pairLaw_of_paramLaw_pair (U := tiltedStep (1 / 2) (1 / 4)) (fun _ => rfl)
    tiltedStepTrainer_paramLaw_zero, ← toPredictor_shuffle_σ₀]
  rfl

/-- The update condition of Def. 5.2 fails. -/
theorem tiltedStepTrainer_not_stepInvariant : ¬ tiltedStepTrainer.StepInvariant C₁ := by
  intro h
  have hne : rd wTilt ≠ (rd wTilt).shuffle σ₀' := wTilt_tilted.toPredictor_ne
  have hl := tiltedStepTrainer_law_zero
  have hp := tiltedStepTrainer_pairLaw_zero
  have g1 : 0 < (tiltedStepTrainer.law 0).prob (rd wTilt) := by
    rw [hl, FinDist.prob_pair_left _ _ hne]; norm_num
  have g2 : 0 < (tiltedStepTrainer.law 0).prob ((rd wTilt).shuffle σ₀') := by
    rw [hl, FinDist.prob_pair_right _ _ hne]; norm_num
  have key := h σ₀' σ₀_mem_C₁ 0 (rd wTilt) (rd (tiltedStep (1 / 2) (1 / 4) wTilt)) g1 g2
  rw [Trainer.transProb_pair_right hl hp (by norm_num) hne,
    Trainer.transProb_pair_left hl hp (by norm_num) hne, ite_eq_left rfl,
    ite_eq_right tiltedStep_not_equivariant] at key
  exact zero_ne_one key

/-- The trajectory law is not invariant. -/
theorem tiltedStepTrainer_not_consequenceInvariant :
    ¬ tiltedStepTrainer.ConsequenceInvariant C₁ := fun h =>
  tiltedStepTrainer_not_stepInvariant (h.stepInvariant _)

/-- **Deliverable 4, version B.**  Req. 5.4 (a) holds and Req. 5.4 (b) fails, here through the
update itself. -/
theorem counterexample_tiltedStep :
    ObjectiveInvariant C₁ J₁ ∧ ¬ tiltedStepTrainer.JointQueryLawInvariant C₁ :=
  ⟨J₁_objectiveInvariant, fun h =>
    tiltedStepTrainer_not_consequenceInvariant h.consequenceInvariant⟩

end Tier0.Toy
