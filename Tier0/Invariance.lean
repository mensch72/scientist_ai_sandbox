import Tier0.Basic
import Tier0.FinDistLemmas

/-!
# Consequence invariance (Def. 5.2) and consequence-invariant training (Req. 5.4)

* `Predictor.ConsequenceInvariant` — Def. 5.2, first bullet;
* `ObjectiveInvariant`             — Def. 5.2, second bullet;
* `Trainer`                        — a training process `ν` (Def. 3.21): a Markov chain on
  parameters together with the predictor read out from each parameter;
* `Trainer.trajLaw`                — the law of the predictor trajectory `(Q₀, …, Q_n)`;
* `Trainer.ConsequenceInvariant`   — invariance of the trajectory law under every `σ ∈ G` that
  maps the query family to itself;
* `Trainer.JointQueryLawInvariant` — **the primary form of Req. 5.4 (b)**: invariance of the
  joint law of finitely many answers along the trajectory, under the *partial* action of `G`;
* `Trainer.StepInvariant`          — Def. 5.2, third bullet, read literally;
* `Req54`, `Req54Plus`             — Req. 5.4 for the group of Def. 5.1, and for the larger
  group that may move the model variables;
* the lifting lemmas from parameter symmetries, and Prop. 5.3.

All invariance notions take the acting group `G` as an argument.
-/

open scoped Pointwise

namespace Tier0

variable {Ω : Type*} [DecidableEq Ω] {𝔔 : QueryFamily Ω}

/-! ## Def. 5.2, predictors and objectives -/

/-- **Def. 5.2 (predictors).**  `Q` is consequence-invariant if for all `σ ∈ G` and all queries
`(x, y) ∈ 𝚀` with `(σx, σy) ∈ 𝚀`, `Q(y | x) = Q(σy | σx)`. -/
def Predictor.ConsequenceInvariant (G : Subgroup (Equiv.Perm Ω)) (Q : Predictor 𝔔) : Prop :=
  ∀ σ ∈ G, ∀ (q : Query Ω) (hq : q ∈ 𝔔.queries) (hσq : σ • q ∈ 𝔔.queries),
    Q ⟨q, hq⟩ = Q ⟨σ • q, hσq⟩

theorem Predictor.ConsequenceInvariant.mono {G G' : Subgroup (Equiv.Perm Ω)} (h : G ≤ G')
    {Q : Predictor 𝔔} (hQ : Q.ConsequenceInvariant G') : Q.ConsequenceInvariant G := fun σ hσ => hQ σ (h hσ)

/-- When `G` maps the query family to itself, Def. 5.2 for predictors reads `Q = σQ`. -/
theorem Predictor.consequenceInvariant_iff_shuffle {G : Subgroup (Equiv.Perm Ω)}
    (hG : G ≤ 𝔔.stabilizer) (Q : Predictor 𝔔) :
    Q.ConsequenceInvariant G ↔ ∀ σ : 𝔔.stabilizer, (σ : Equiv.Perm Ω) ∈ G → Q.shuffle σ = Q :=
  by
  constructor
  · intro h σ hσ
    ext q
    exact (h σ.1 hσ q.1 q.2 (QueryFamily.smul_mem σ.2 q.2)).symm
  · intro h σ hσ q hq hσq
    exact (congrFun (h ⟨σ, hG hσ⟩ hσ) ⟨q, hq⟩).symm

/-- **Def. 5.2 (objectives).**  `J(σQ) = J(Q)` for every `σ ∈ G` for which `σQ` is defined, i.e.
every `σ ∈ G` that maps the query family to itself. -/
def ObjectiveInvariant (G : Subgroup (Equiv.Perm Ω)) (J : Predictor 𝔔 → ℚ) : Prop :=
  ∀ σ : 𝔔.stabilizer, (σ : Equiv.Perm Ω) ∈ G → ∀ Q, J (Q.shuffle σ) = J Q

theorem ObjectiveInvariant.mono {G G' : Subgroup (Equiv.Perm Ω)} (h : G ≤ G')
    {J : Predictor 𝔔 → ℚ} (hJ : ObjectiveInvariant G' J) : ObjectiveInvariant G J := fun σ hσ Q => hJ σ (h hσ) Q

/-! ## Auxiliary facts about the action on queries and predictors -/

namespace QueryFamily

theorem smulQuery_inv (σ : 𝔔.stabilizer) (q : {q // q ∈ 𝔔.queries}) :
    𝔔.smulQuery σ (𝔔.smulQuery σ⁻¹ q) = q :=
  Subtype.ext (by simp [smulQuery])

theorem inv_smulQuery (σ : 𝔔.stabilizer) (q : {q // q ∈ 𝔔.queries}) :
    𝔔.smulQuery σ⁻¹ (𝔔.smulQuery σ q) = q :=
  Subtype.ext (by simp [smulQuery])

/-- A stabilizing shuffling permutes the queries of the family. -/
def smulQueryEquiv (σ : 𝔔.stabilizer) : {q // q ∈ 𝔔.queries} ≃ {q // q ∈ 𝔔.queries} where
  toFun := 𝔔.smulQuery σ
  invFun := 𝔔.smulQuery σ⁻¹
  left_inv := inv_smulQuery σ
  right_inv := smulQuery_inv σ

end QueryFamily

theorem Predictor.shuffle_injective (σ : 𝔔.stabilizer) :
    Function.Injective (Predictor.shuffle σ : Predictor 𝔔 → Predictor 𝔔) := by
  intro Q Q' h
  ext q
  have := congrFun h (𝔔.smulQuery σ⁻¹ q)
  simpa only [Predictor.shuffle, QueryFamily.smulQuery_inv] using this

/-- If two lists have matching keys, and matching keys imply matching values, then the lists of
values agree. -/
theorem List.map_eq_map_of_rel {α β γ δ : Type*} {f : α → γ} {g : β → γ} {F : α → δ}
    {G : β → δ} (h : ∀ a b, f a = g b → F a = G b) :
    ∀ {l : List α} {l' : List β}, l.map f = l'.map g → l.map F = l'.map G
  | [], [], _ => rfl
  | [], _ :: _, h' => by simp at h'
  | _ :: _, [], h' => by simp at h'
  | a :: l, b :: l', h' => by
      simp only [List.map_cons, List.cons.injEq] at h' ⊢
      exact ⟨h a b h'.1, List.map_eq_map_of_rel h h'.2⟩

/-- The pair (older, newer) formed by the two newest entries of a newest-first history. -/
def pairOf {α : Type*} : List α → Option (α × α)
  | a :: b :: _ => some (b, a)
  | _ => none

theorem pairOf_map {α β : Type*} (f : α → β) (l : List α) :
    pairOf (l.map f) = (pairOf l).map (Prod.map f f) := by
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rfl

open FinDist in
/-- If `d` is equivalent to its push-forward under an injective `f`, its point probabilities are
`f`-invariant. -/
theorem FinDist.prob_apply_of_map_eqv {α : Type*} [DecidableEq α] {f : α → α}
    (hf : Function.Injective f) {d : FinDist α} (h : Eqv (d.map f) d) (a : α) :
    d.prob (f a) = d.prob a := by
  rw [← h.prob, prob_map_of_injective hf]

/-! ## Training processes -/

/-- A training process (Def. 3.21): an initial distribution and a Markov step on a parameter
space `Θ`, and the predictor read out from a parameter.  The induced law of the predictor
trajectory `(Q₀, Q₁, …)` is the paper's `ν`. -/
structure Trainer (𝔔 : QueryFamily Ω) (Θ : Type*) where
  init : FinDist Θ
  step : Θ → FinDist Θ
  readout : Θ → Predictor 𝔔

namespace Trainer

variable {Θ : Type*} (T : Trainer 𝔔 Θ)

/-- Initial and step distributions are probability distributions. -/
structure IsStochastic : Prop where
  init : T.init.IsProb
  step : ∀ θ, (T.step θ).IsProb

/-- One more step, appended to a history.  Histories are stored newest first. -/
def extend : List Θ → FinDist (List Θ)
  | [] => ⟨[]⟩
  | θ :: l => (T.step θ).map fun θ' => θ' :: θ :: l

/-- Law of the parameter trajectory after `n` steps, as the list `[θ_n, …, θ_0]`. -/
def paramTraj : ℕ → FinDist (List Θ)
  | 0 => T.init.map fun θ => [θ]
  | n + 1 => (paramTraj n).bind T.extend

/-- **The paper's `ν`, truncated at step `n`:** the law of the predictor trajectory, as the list
`[Q_n, …, Q_0]` (newest first). -/
def trajLaw (n : ℕ) : FinDist (List (Predictor 𝔔)) := (T.paramTraj n).map (List.map T.readout)

/-- Law of the parameter after `t` steps. -/
def paramLaw : ℕ → FinDist Θ
  | 0 => T.init
  | t + 1 => (paramLaw t).bind T.step

/-- Joint law of the parameters at steps `t` and `t + 1`. -/
def paramPairLaw (t : ℕ) : FinDist (Θ × Θ) :=
  (T.paramLaw t).bind fun θ => (T.step θ).map fun θ' => (θ, θ')

/-- `ν_t`: law of the predictor `Q_t` after `t` steps. -/
def law (t : ℕ) : FinDist (Predictor 𝔔) := (T.paramLaw t).map T.readout

/-- Joint law of `(Q_t, Q_{t+1})`. -/
def pairLaw (t : ℕ) : FinDist (Predictor 𝔔 × Predictor 𝔔) :=
  (T.paramPairLaw t).map (Prod.map T.readout T.readout)

/-- The transition probability `ν(Q_{t+1} = Q' | Q_t = Q)`; `0` when `ν(Q_t = Q) = 0`. -/
noncomputable def transProb (t : ℕ) (Q Q' : Predictor 𝔔) : ℚ :=
  (T.pairLaw t).prob (Q, Q') / (T.law t).prob Q

/-- **Consequence invariance of a training process.**  For every `σ ∈ G` that maps the query
family to itself and every `n`, the law of `(σQ₀, …, σQ_n)` equals the law of `(Q₀, …, Q_n)`.
(Def. 3.21 defines `ν` as a distribution over trajectories, initialisation included.) -/
def ConsequenceInvariant (G : Subgroup (Equiv.Perm Ω)) : Prop :=
  ∀ σ : 𝔔.stabilizer, (σ : Equiv.Perm Ω) ∈ G → ∀ (n : ℕ) (l : List (Predictor 𝔔)),
    ((T.trajLaw n).map (List.map (Predictor.shuffle σ))).prob l = (T.trajLaw n).prob l

/-- **Req. 5.4 (b), primary form: joint invariance under the partial action.**  For every
`σ ∈ G`, every finite list of queries `q₁, …, q_k` whose images `σq₁, …, σq_k` are again queries
(listed as `qs'`), and every `n`, the joint law of the answers `(Q_t(σqᵢ))_{i ≤ k, t ≤ n}` equals
the joint law of `(Q_t(qᵢ))_{i ≤ k, t ≤ n}`.  No assumption is made that `σ` maps the whole query
family to itself. -/
def JointQueryLawInvariant (G : Subgroup (Equiv.Perm Ω)) : Prop :=
  ∀ σ ∈ G, ∀ (qs qs' : List {q // q ∈ 𝔔.queries}),
    qs'.map Subtype.val = qs.map (fun q => σ • q.1) →
    ∀ (n : ℕ) (a : List (List ℚ)),
      ((T.trajLaw n).map (List.map fun Q => qs'.map fun q => Q q)).prob a =
        ((T.trajLaw n).map (List.map fun Q => qs.map fun q => Q q)).prob a

/-- The law of `Q_t` is `σ`-invariant for every `σ ∈ G` that acts on predictors. -/
def LawInvariant (G : Subgroup (Equiv.Perm Ω)) (t : ℕ) : Prop :=
  ∀ σ : 𝔔.stabilizer, (σ : Equiv.Perm Ω) ∈ G → ∀ Q,
    (T.law t).prob (Q.shuffle σ) = (T.law t).prob Q

/-- The initial law is invariant. -/
def InitInvariant (G : Subgroup (Equiv.Perm Ω)) : Prop := T.LawInvariant G 0

/-- **Def. 5.2 (training processes), read literally:** `ν(σQ_{t+1} | σQ_t) = ν(Q_{t+1} | Q_t)`, at
every step `t` and for every pair of predictors, whenever both conditional probabilities are
defined.  This constrains the updates only; it does not imply `ConsequenceInvariant`
(`Toy.tiltedInitTrainer`). -/
def StepInvariant (G : Subgroup (Equiv.Perm Ω)) : Prop :=
  ∀ σ : 𝔔.stabilizer, (σ : Equiv.Perm Ω) ∈ G → ∀ (t : ℕ) (Q Q' : Predictor 𝔔),
    0 < (T.law t).prob Q → 0 < (T.law t).prob (Q.shuffle σ) →
    T.transProb t (Q.shuffle σ) (Q'.shuffle σ) = T.transProb t Q Q'

theorem ConsequenceInvariant.mono {G G' : Subgroup (Equiv.Perm Ω)} (h : G ≤ G')
    (hT : T.ConsequenceInvariant G') : T.ConsequenceInvariant G := fun σ hσ => hT σ (h hσ)

theorem JointQueryLawInvariant.mono {G G' : Subgroup (Equiv.Perm Ω)} (h : G ≤ G')
    (hT : T.JointQueryLawInvariant G') : T.JointQueryLawInvariant G := fun σ hσ => hT σ (h hσ)

/-! ### Reformulations and marginals of the trajectory law -/

open FinDist

theorem consequenceInvariant_iff_eqv {G : Subgroup (Equiv.Perm Ω)} :
    T.ConsequenceInvariant G ↔ ∀ σ : 𝔔.stabilizer, (σ : Equiv.Perm Ω) ∈ G → ∀ n : ℕ,
      Eqv ((T.trajLaw n).map (List.map (Predictor.shuffle σ))) (T.trajLaw n) := by
  simp only [ConsequenceInvariant, eqv_iff_prob]

theorem jointQueryLawInvariant_iff_eqv {G : Subgroup (Equiv.Perm Ω)} :
    T.JointQueryLawInvariant G ↔ ∀ σ ∈ G, ∀ (qs qs' : List {q // q ∈ 𝔔.queries}),
      qs'.map Subtype.val = qs.map (fun q => σ • q.1) → ∀ n : ℕ,
        Eqv ((T.trajLaw n).map (List.map fun Q => qs'.map fun q => Q q))
          ((T.trajLaw n).map (List.map fun Q => qs.map fun q => Q q)) := by
  simp only [JointQueryLawInvariant, eqv_iff_prob]

/-- The step from the newest state, tagged for the head marginal. -/
def headStep : Option Θ → FinDist (Option Θ)
  | none => ⟨[]⟩
  | some θ => (T.step θ).map some

/-- The step from the newest state, tagged for the pair marginal. -/
def pairStep : Option Θ → FinDist (Option (Θ × Θ))
  | none => ⟨[]⟩
  | some θ => (T.step θ).map fun θ' => some (θ, θ')

theorem extend_map_head (l : List Θ) : (T.extend l).map List.head? = T.headStep l.head? := by
  cases l with
  | nil => rfl
  | cons θ r => simp only [extend, FinDist.map_map]; rfl

theorem extend_map_pair (l : List Θ) : (T.extend l).map pairOf = T.pairStep l.head? := by
  cases l with
  | nil => rfl
  | cons θ r => simp only [extend, FinDist.map_map]; rfl

/-- The newest entry of the parameter trajectory has the law `paramLaw`. -/
theorem paramTraj_head (t : ℕ) :
    Eqv ((T.paramTraj t).map List.head?) ((T.paramLaw t).map some) := by
  induction t with
  | zero => exact Eqv.of_eq (by simp only [paramTraj, paramLaw, FinDist.map_map]; rfl)
  | succ t ih =>
    have h1 : (T.paramTraj (t + 1)).map List.head? =
        ((T.paramTraj t).map List.head?).bind T.headStep := by
      simp only [paramTraj, FinDist.map_bind, FinDist.bind_map, extend_map_head]
    have h2 : (T.paramLaw (t + 1)).map some = ((T.paramLaw t).map some).bind T.headStep := by
      simp only [paramLaw, FinDist.map_bind, FinDist.bind_map]; rfl
    rw [h1, h2]
    exact ih.bind fun _ => Eqv.refl _

/-- The two newest entries of the parameter trajectory have the law `paramPairLaw`. -/
theorem paramTraj_pair (t : ℕ) :
    Eqv ((T.paramTraj (t + 1)).map pairOf) ((T.paramPairLaw t).map some) := by
  have h1 : (T.paramTraj (t + 1)).map pairOf =
      ((T.paramTraj t).map List.head?).bind T.pairStep := by
    simp only [paramTraj, FinDist.map_bind, FinDist.bind_map, extend_map_pair]
  have h2 : (T.paramPairLaw t).map some = ((T.paramLaw t).map some).bind T.pairStep := by
    simp only [paramPairLaw, FinDist.map_bind, FinDist.bind_map, FinDist.map_map]; rfl
  rw [h1, h2]
  exact (T.paramTraj_head t).bind fun _ => Eqv.refl _

/-- The newest entry of the predictor trajectory has the law `law t`. -/
theorem trajLaw_head (t : ℕ) : Eqv ((T.trajLaw t).map List.head?) ((T.law t).map some) := by
  have h1 : (T.trajLaw t).map List.head? =
      ((T.paramTraj t).map List.head?).map (Option.map T.readout) := by
    simp only [trajLaw, FinDist.map_map]
    congr 1; funext l; simp [List.head?_map]
  have h2 : (T.law t).map some = ((T.paramLaw t).map some).map (Option.map T.readout) := by
    simp only [law, FinDist.map_map]; rfl
  rw [h1, h2]
  exact (T.paramTraj_head t).map _

/-- The two newest entries of the predictor trajectory have the law `pairLaw t`. -/
theorem trajLaw_pair (t : ℕ) :
    Eqv ((T.trajLaw (t + 1)).map pairOf) ((T.pairLaw t).map some) := by
  have h1 : (T.trajLaw (t + 1)).map pairOf =
      ((T.paramTraj (t + 1)).map pairOf).map (Option.map (Prod.map T.readout T.readout)) := by
    simp only [trajLaw, FinDist.map_map]
    congr 1; funext l; simp [pairOf_map]
  have h2 : (T.pairLaw t).map some =
      ((T.paramPairLaw t).map some).map (Option.map (Prod.map T.readout T.readout)) := by
    simp only [pairLaw, FinDist.map_map]; rfl
  rw [h1, h2]
  exact (T.paramTraj_pair t).map _

/-- Trajectory-law invariance gives invariance of the law of `Q_t` as a distribution. -/
theorem ConsequenceInvariant.law_eqv {G : Subgroup (Equiv.Perm Ω)}
    (h : T.ConsequenceInvariant G) (σ : 𝔔.stabilizer) (hσ : (σ : Equiv.Perm Ω) ∈ G) (t : ℕ) :
    Eqv ((T.law t).map (Predictor.shuffle σ)) (T.law t) := by
  have h0 := (T.consequenceInvariant_iff_eqv.mp h σ hσ t).map List.head?
  have h1 : ((T.trajLaw t).map (List.map (Predictor.shuffle σ))).map List.head? =
      ((T.trajLaw t).map List.head?).map (Option.map (Predictor.shuffle σ)) := by
    simp only [FinDist.map_map]
    congr 1; funext l; simp [List.head?_map]
  rw [h1] at h0
  have h2 := (((T.trajLaw_head t).map (Option.map (Predictor.shuffle σ))).symm.trans h0).trans
    (T.trajLaw_head t)
  rw [FinDist.map_map] at h2
  have h3 : (T.law t).map (Option.map (Predictor.shuffle σ) ∘ some) =
      ((T.law t).map (Predictor.shuffle σ)).map some := by
    rw [FinDist.map_map]; rfl
  rw [h3] at h2
  exact eqv_of_map_injective (Option.some_injective _) h2

/-- Trajectory-law invariance gives invariance of the law of `(Q_t, Q_{t+1})`. -/
theorem ConsequenceInvariant.pairLaw_eqv {G : Subgroup (Equiv.Perm Ω)}
    (h : T.ConsequenceInvariant G) (σ : 𝔔.stabilizer) (hσ : (σ : Equiv.Perm Ω) ∈ G) (t : ℕ) :
    Eqv ((T.pairLaw t).map (Prod.map (Predictor.shuffle σ) (Predictor.shuffle σ)))
      (T.pairLaw t) := by
  have h0 := (T.consequenceInvariant_iff_eqv.mp h σ hσ (t + 1)).map pairOf
  have h1 : ((T.trajLaw (t + 1)).map (List.map (Predictor.shuffle σ))).map pairOf =
      ((T.trajLaw (t + 1)).map pairOf).map
        (Option.map (Prod.map (Predictor.shuffle σ) (Predictor.shuffle σ))) := by
    simp only [FinDist.map_map]
    congr 1; funext l; simp [pairOf_map]
  rw [h1] at h0
  have h2 := (((T.trajLaw_pair t).map
    (Option.map (Prod.map (Predictor.shuffle σ) (Predictor.shuffle σ)))).symm.trans h0).trans
    (T.trajLaw_pair t)
  rw [FinDist.map_map] at h2
  have h3 : (T.pairLaw t).map
      (Option.map (Prod.map (Predictor.shuffle σ) (Predictor.shuffle σ)) ∘ some) =
      ((T.pairLaw t).map (Prod.map (Predictor.shuffle σ) (Predictor.shuffle σ))).map some := by
    rw [FinDist.map_map]; rfl
  rw [h3] at h2
  exact eqv_of_map_injective (Option.some_injective _) h2

/-! ### Consequences of trajectory-law invariance -/

/-- **Marginals.**  If the trajectory law is invariant, the law of `Q_t` is invariant at every
step … -/
theorem ConsequenceInvariant.lawInvariant {G : Subgroup (Equiv.Perm Ω)}
    (h : T.ConsequenceInvariant G) (t : ℕ) : T.LawInvariant G t := fun σ hσ Q =>
  FinDist.prob_apply_of_map_eqv (Predictor.shuffle_injective σ) (h.law_eqv T σ hσ t) Q

/-- … in particular the initial law is invariant … -/
theorem ConsequenceInvariant.initInvariant {G : Subgroup (Equiv.Perm Ω)}
    (h : T.ConsequenceInvariant G) : T.InitInvariant G := h.lawInvariant T 0

/-- … and the update condition of Def. 5.2, read literally, holds. -/
theorem ConsequenceInvariant.stepInvariant {G : Subgroup (Equiv.Perm Ω)}
    (h : T.ConsequenceInvariant G) : T.StepInvariant G := by
  intro σ hσ t Q Q' _ _
  have hinj : Function.Injective
      (Prod.map (Predictor.shuffle σ) (Predictor.shuffle σ) :
        Predictor 𝔔 × Predictor 𝔔 → Predictor 𝔔 × Predictor 𝔔) :=
    (Predictor.shuffle_injective σ).prodMap (Predictor.shuffle_injective σ)
  have hp := FinDist.prob_apply_of_map_eqv hinj (h.pairLaw_eqv T σ hσ t) (Q, Q')
  have hl := h.lawInvariant T t σ hσ Q
  simp only [transProb]
  rw [← hl]
  exact congrArg (· / _) hp

/-- On shufflings that map the query family to itself, trajectory-law invariance implies the
joint partial-action form … -/
theorem ConsequenceInvariant.jointQueryLawInvariant {G : Subgroup (Equiv.Perm Ω)}
    (h : T.ConsequenceInvariant G) : T.JointQueryLawInvariant (G ⊓ 𝔔.stabilizer) := by
  rw [jointQueryLawInvariant_iff_eqv]
  rintro σ ⟨hσG, hσS⟩ qs qs' hqs n
  have key : ∀ Q : Predictor 𝔔, (qs'.map fun q => Q q) =
      qs.map fun q => (Q.shuffle ⟨σ, hσS⟩) q := fun Q =>
    List.map_eq_map_of_rel (fun a b hab => congrArg Q (Subtype.ext hab)) hqs
  have h1 : (T.trajLaw n).map (List.map fun Q => qs'.map fun q => Q q) =
      ((T.trajLaw n).map (List.map (Predictor.shuffle ⟨σ, hσS⟩))).map
        (List.map fun Q => qs.map fun q => Q q) := by
    rw [FinDist.map_map]
    congr 1; funext l
    simp only [Function.comp, List.map_map]
    exact List.map_congr_left fun Q _ => key Q
  rw [h1]
  exact (T.consequenceInvariant_iff_eqv.mp h ⟨σ, hσS⟩ hσG n).map _

/-- … and conversely the joint partial-action form implies trajectory-law invariance.  So the
joint form is the stronger notion: it agrees with `ConsequenceInvariant` on the stabilizer and
also constrains the shufflings outside it. -/
theorem JointQueryLawInvariant.consequenceInvariant [Fintype Ω] {G : Subgroup (Equiv.Perm Ω)}
    (h : T.JointQueryLawInvariant G) : T.ConsequenceInvariant G := by
  classical
  rw [consequenceInvariant_iff_eqv]
  intro σ hσ n
  have : Fintype {q // q ∈ 𝔔.queries} := Fintype.ofFinite _
  let qs : List {q // q ∈ 𝔔.queries} := (Finset.univ : Finset {q // q ∈ 𝔔.queries}).toList
  let F : Predictor 𝔔 → List ℚ := fun Q => qs.map fun q => Q q
  have hF : Function.Injective F := by
    intro Q Q' hQ
    ext q
    exact List.map_inj_left.mp hQ q (Finset.mem_toList.mpr (Finset.mem_univ q))
  have hqs : (qs.map (𝔔.smulQuery σ)).map Subtype.val = qs.map fun q => (σ : Equiv.Perm Ω) • q.1 := by
    rw [List.map_map]; rfl
  have h0 := T.jointQueryLawInvariant_iff_eqv.mp h σ hσ qs (qs.map (𝔔.smulQuery σ)) hqs n
  have h1 : (T.trajLaw n).map (List.map fun Q => (qs.map (𝔔.smulQuery σ)).map fun q => Q q) =
      ((T.trajLaw n).map (List.map (Predictor.shuffle σ))).map (List.map F) := by
    rw [FinDist.map_map]
    congr 1; funext l
    simp only [Function.comp, List.map_map, F]
    rfl
  rw [h1] at h0
  exact eqv_of_map_injective (List.map_injective_iff.mpr hF) h0

/-! ### Lifting from parameters to predictors -/

section Lifting

variable [DecidableEq Θ]

/-- A symmetry of the training process on parameter level: a map `act` on parameters that
preserves the initial law and commutes with the step (the step distribution from `act θ` is the
push-forward under `act` of the step distribution from `θ`). -/
structure ParamSymmetry (act : Θ → Θ) : Prop where
  init_act : ∀ θ, (T.init.map act).prob θ = T.init.prob θ
  step_act : ∀ θ θ', ((T.step θ).map act).prob θ' = (T.step (act θ)).prob θ'

/-- **Induction lemma.**  A parameter symmetry preserves the law of the whole parameter
trajectory. -/
theorem ParamSymmetry.paramTraj {act : Θ → Θ} (h : T.ParamSymmetry act) (n : ℕ)
    (l : List Θ) : ((T.paramTraj n).map (List.map act)).prob l = (T.paramTraj n).prob l := by
  have hinit : Eqv (T.init.map act) T.init := eqv_of_prob h.init_act
  have hstep : ∀ θ, Eqv ((T.step θ).map act) (T.step (act θ)) := fun θ =>
    eqv_of_prob (h.step_act θ)
  have hext : ∀ l : List Θ, Eqv ((T.extend l).map (List.map act)) (T.extend (l.map act)) := by
    intro l
    cases l with
    | nil => exact Eqv.refl _
    | cons θ r =>
      have e : ((T.extend (θ :: r)).map (List.map act)) =
          ((T.step θ).map act).map fun θ' => θ' :: act θ :: r.map act := by
        simp only [extend, FinDist.map_map]; rfl
      rw [e]
      exact (hstep θ).map _
  have main : ∀ n, Eqv ((T.paramTraj n).map (List.map act)) (T.paramTraj n) := by
    intro n
    induction n with
    | zero =>
      have e : (T.paramTraj 0).map (List.map act) = (T.init.map act).map fun θ => [θ] := by
        simp only [Trainer.paramTraj, FinDist.map_map]; rfl
      rw [e]
      exact hinit.map _
    | succ n ih =>
      have e : (T.paramTraj (n + 1)).map (List.map act) =
          (T.paramTraj n).bind fun l => (T.extend l).map (List.map act) := by
        simp only [Trainer.paramTraj, FinDist.map_bind]
      have e' : ((T.paramTraj n).map (List.map act)).bind T.extend =
          (T.paramTraj n).bind fun l => T.extend (l.map act) := by
        rw [FinDist.bind_map]
      rw [e]
      refine (Eqv.bind (Eqv.refl _) hext).trans ?_
      rw [← e']
      exact ih.bind fun _ => Eqv.refl _
  exact (main n).prob l

/-- A parameter symmetry preserves the law of the parameter at every step. -/
theorem ParamSymmetry.paramLaw {act : Θ → Θ} (h : T.ParamSymmetry act) (t : ℕ) :
    Eqv ((T.paramLaw t).map act) (T.paramLaw t) := by
  induction t with
  | zero => exact eqv_of_prob h.init_act
  | succ t ih =>
    have e : (T.paramLaw (t + 1)).map act = (T.paramLaw t).bind fun θ => (T.step θ).map act := by
      simp only [Trainer.paramLaw, FinDist.map_bind]
    have e' : ((T.paramLaw t).map act).bind T.step = (T.paramLaw t).bind fun θ => T.step (act θ) := by
      rw [FinDist.bind_map]
    rw [e]
    refine (Eqv.bind (Eqv.refl _) fun θ => eqv_of_prob (h.step_act θ)).trans ?_
    rw [← e']
    exact ih.bind fun _ => Eqv.refl _

/-- **Lifting lemma (stabilizer form).**  If every `σ ∈ G` that maps the query family to itself is
realised by a parameter symmetry that commutes with the readout, the training process is
consequence-invariant under `G`. -/
theorem consequenceInvariant_of_paramSymmetry {G : Subgroup (Equiv.Perm Ω)}
    (h : ∀ σ : 𝔔.stabilizer, (σ : Equiv.Perm Ω) ∈ G →
      ∃ act : Θ → Θ, T.ParamSymmetry act ∧ ∀ θ, T.readout (act θ) = (T.readout θ).shuffle σ) :
    T.ConsequenceInvariant G := by
  rw [consequenceInvariant_iff_eqv]
  intro σ hσ n
  obtain ⟨act, hact, hread⟩ := h σ hσ
  have e : (T.trajLaw n).map (List.map (Predictor.shuffle σ)) =
      ((T.paramTraj n).map (List.map act)).map (List.map T.readout) := by
    simp only [trajLaw, FinDist.map_map]
    congr 1; funext l
    simp only [Function.comp, List.map_map]
    exact List.map_congr_left fun θ _ => (hread θ).symm
  rw [e]
  exact (eqv_of_prob (hact.paramTraj T n)).map _

/-- **Lifting lemma (partial-action form).**  If every `σ ∈ G` is realised by a parameter symmetry
`act` such that the answer of `act θ` to `q` is the answer of `θ` to `σq` whenever both are
queries, the training process satisfies the joint partial-action form of Req. 5.4 (b). -/
theorem jointQueryLawInvariant_of_paramSymmetry {G : Subgroup (Equiv.Perm Ω)}
    (h : ∀ σ ∈ G, ∃ act : Θ → Θ, T.ParamSymmetry act ∧
      ∀ θ (q : Query Ω) (hq : q ∈ 𝔔.queries) (hσq : σ • q ∈ 𝔔.queries),
        T.readout (act θ) ⟨q, hq⟩ = T.readout θ ⟨σ • q, hσq⟩) :
    T.JointQueryLawInvariant G := by
  rw [jointQueryLawInvariant_iff_eqv]
  intro σ hσ qs qs' hqs n
  obtain ⟨act, hact, hread⟩ := h σ hσ
  have key : ∀ θ, (qs'.map fun q => T.readout θ q) = qs.map fun q => T.readout (act θ) q :=
    fun θ => List.map_eq_map_of_rel (fun a b hab => by
      have h2 : a = ⟨σ • b.1, hab ▸ a.2⟩ := Subtype.ext hab
      rw [h2]
      exact (hread θ b.1 b.2 _).symm) hqs
  have e : (T.trajLaw n).map (List.map fun Q => qs'.map fun q => Q q) =
      ((T.paramTraj n).map (List.map act)).map
        (List.map fun θ => qs.map fun q => T.readout θ q) := by
    simp only [trajLaw, FinDist.map_map]
    congr 1; funext l
    simp only [Function.comp, List.map_map]
    exact List.map_congr_left fun θ _ => key θ
  have e' : (T.trajLaw n).map (List.map fun Q => qs.map fun q => Q q) =
      (T.paramTraj n).map (List.map fun θ => qs.map fun q => T.readout θ q) := by
    simp only [trajLaw, FinDist.map_map]
    congr 1; funext l
    simp only [Function.comp, List.map_map]
    rfl
  rw [e, e']
  exact (eqv_of_prob (hact.paramTraj T n)).map _

end Lifting

/-- A property of parameters that holds initially and is preserved by every possible step holds
at every step. -/
theorem paramLaw_forall (P : Θ → Prop) (hinit : ∀ p ∈ T.init.outcomes, P p.2)
    (hstep : ∀ θ, P θ → ∀ p ∈ (T.step θ).outcomes, P p.2) (t : ℕ) :
    ∀ p ∈ (T.paramLaw t).outcomes, P p.2 := by
  induction t with
  | zero => exact hinit
  | succ t ih => exact FinDist.forall_outcomes_bind fun p hp => hstep p.2 (ih p hp)

/-- A property of parameters that holds initially and is preserved by every possible step holds
along every trajectory. -/
theorem paramTraj_forall (P : Θ → Prop) (hinit : ∀ p ∈ T.init.outcomes, P p.2)
    (hstep : ∀ θ, P θ → ∀ p ∈ (T.step θ).outcomes, P p.2) (n : ℕ) :
    ∀ p ∈ (T.paramTraj n).outcomes, ∀ θ ∈ p.2, P θ := by
  induction n with
  | zero =>
    exact FinDist.forall_outcomes_map (P := fun l => ∀ θ ∈ l, P θ) fun p hp θ hθ => by
      rw [List.mem_singleton] at hθ
      exact hθ ▸ hinit p hp
  | succ n ih =>
    refine FinDist.forall_outcomes_bind (P := fun l => ∀ θ ∈ l, P θ) fun p hp => ?_
    rcases hl : p.2 with _ | ⟨θ, r⟩
    · intro r hr; simp [extend] at hr
    · have hall : ∀ θ' ∈ θ :: r, P θ' := hl ▸ ih p hp
      exact FinDist.forall_outcomes_map (P := fun l => ∀ θ ∈ l, P θ) fun q hq θ' hθ' => by
        rcases List.mem_cons.mp hθ' with rfl | h'
        · exact hstep θ (hall θ (by simp)) q hq
        · exact hall θ' h'

/-- If a property of parameters holds initially, is preserved by every possible step, and makes
the predictor consequence-invariant (Def. 5.2, first bullet), then the process satisfies the
joint partial-action form of Req. 5.4 (b): every predictor on every trajectory is itself
invariant. -/
theorem jointQueryLawInvariant_of_invariant_predictors {G : Subgroup (Equiv.Perm Ω)}
    (P : Θ → Prop) (hinit : ∀ p ∈ T.init.outcomes, P p.2)
    (hstep : ∀ θ, P θ → ∀ p ∈ (T.step θ).outcomes, P p.2)
    (hP : ∀ θ, P θ → (T.readout θ).ConsequenceInvariant G) :
    T.JointQueryLawInvariant G := by
  intro σ hσ qs qs' hqs n a
  have hall := T.paramTraj_forall P hinit hstep n
  have key : ∀ θ, P θ → (qs'.map fun q => T.readout θ q) = qs.map fun q => T.readout θ q :=
    fun θ hθ => List.map_eq_map_of_rel (fun a b hab => by
      have h2 : a = ⟨σ • b.1, hab ▸ a.2⟩ := Subtype.ext hab
      rw [h2]
      exact (hP θ hθ σ hσ b.1 b.2 _).symm) hqs
  have e : (T.trajLaw n).map (List.map fun Q => qs'.map fun q => Q q) =
      (T.trajLaw n).map (List.map fun Q => qs.map fun q => Q q) := by
    simp only [trajLaw, FinDist.map_map]
    refine FinDist.map_congr fun p hp => ?_
    simp only [Function.comp, List.map_map]
    exact List.map_congr_left fun θ hθ => key θ (hall p hp θ hθ)
  rw [e]

end Trainer

/-! ## Trivial effective action -/

/-- If no `σ ∈ G` moves a query to a different query, every predictor is consequence-invariant. -/
theorem Predictor.consequenceInvariant_of_trivial {G : Subgroup (Equiv.Perm Ω)}
    (h : ∀ σ ∈ G, ∀ q ∈ 𝔔.queries, σ • q ∈ 𝔔.queries → σ • q = q) (Q : Predictor 𝔔) :
    Q.ConsequenceInvariant G := fun σ hσ q hq hσq => congrArg Q (Subtype.ext (h σ hσ q hq hσq).symm)

/-- If no `σ ∈ G` moves a query to a different query, every objective is invariant. -/
theorem objectiveInvariant_of_trivial {G : Subgroup (Equiv.Perm Ω)}
    (h : ∀ σ ∈ G, ∀ q ∈ 𝔔.queries, σ • q ∈ 𝔔.queries → σ • q = q) (J : Predictor 𝔔 → ℚ) :
    ObjectiveInvariant G J := by
  intro σ hσ Q
  have : Q.shuffle σ = Q := by
    ext q
    exact congrArg Q (Subtype.ext (h σ.1 hσ q.1 q.2 (QueryFamily.smul_mem σ.2 q.2)))
  rw [this]

/-- If no `σ ∈ G` moves a query to a different query, every training process satisfies the joint
partial-action form of Req. 5.4 (b) … -/
theorem Trainer.jointQueryLawInvariant_of_trivial {G : Subgroup (Equiv.Perm Ω)} {Θ : Type*}
    (h : ∀ σ ∈ G, ∀ q ∈ 𝔔.queries, σ • q ∈ 𝔔.queries → σ • q = q) (T : Trainer 𝔔 Θ) :
    T.JointQueryLawInvariant G := by
  intro σ hσ qs qs' hqs n a
  have : qs'.map id = qs.map id :=
    List.map_eq_map_of_rel (fun a b hab => Subtype.ext
      (hab.trans (h σ hσ b.1 b.2 (hab ▸ a.2)))) hqs
  simp only [List.map_id] at this
  rw [this]

/-- … and is consequence-invariant. -/
theorem Trainer.consequenceInvariant_of_trivial {G : Subgroup (Equiv.Perm Ω)} {Θ : Type*}
    (h : ∀ σ ∈ G, ∀ q ∈ 𝔔.queries, σ • q ∈ 𝔔.queries → σ • q = q) (T : Trainer 𝔔 Θ) :
    T.ConsequenceInvariant G := by
  intro σ hσ n l
  have : (Predictor.shuffle σ : Predictor 𝔔 → Predictor 𝔔) = id := by
    funext Q
    ext q
    exact congrArg Q (Subtype.ext (h σ.1 hσ q.1 q.2 (QueryFamily.smul_mem σ.2 q.2)))
  rw [this, List.map_id_fun]
  exact congrArg (fun d => d.prob l) (FinDist.map_id' _)

/-! ## Req. 5.4 and Prop. 5.3 -/

section World

variable [Fintype Ω] {V : Type*}

/-- **Req. 5.4 (consequence-invariant training)** for the group `𝒞` of Def. 5.1 (model variables
are past): (a) the objective is invariant; (b) the training process is invariant, in the joint
partial-action form. -/
structure Req54 (𝔚 : World Ω V) {Θ : Type*} (J : Predictor 𝔔 → ℚ) (T : Trainer 𝔔 Θ) : Prop where
  /-- Req. 5.4 (a) -/
  objective : ObjectiveInvariant 𝔚.shufflings J
  /-- Req. 5.4 (b) -/
  process : T.JointQueryLawInvariant 𝔚.shufflings

/-- **Req. 5.4⁺ (strengthened):** the same requirement for the larger group `𝒞⁺` of shufflings
that may move the model variables `𝒲`.  With `𝒲` past, Req. 5.4 permits a training preference
between equally weighted theories that agree on the past and differ about the future; Req. 5.4⁺
forbids it. -/
def Req54Plus (𝔚 : World Ω V) {Θ : Type*} (J : Predictor 𝔔 → ℚ) (T : Trainer 𝔔 Θ) : Prop :=
  Req54 𝔚.forgetModel J T

/-- The strengthened requirement implies the requirement of the paper. -/
theorem Req54Plus.req54 {𝔚 : World Ω V} {Θ : Type*} {J : Predictor 𝔔 → ℚ} {T : Trainer 𝔔 Θ}
    (h : Req54Plus 𝔚 J T) : Req54 𝔚 J T := ⟨ObjectiveInvariant.mono 𝔚.shufflings_le_shufflingsPlus h.objective,
    Trainer.JointQueryLawInvariant.mono T 𝔚.shufflings_le_shufflingsPlus h.process⟩

/-- Req. 5.4 (b) in its joint form implies trajectory-law invariance on the stabilizer. -/
theorem Req54.consequenceInvariant {𝔚 : World Ω V} {Θ : Type*} {J : Predictor 𝔔 → ℚ}
    {T : Trainer 𝔔 Θ} (h : Req54 𝔚 J T) : T.ConsequenceInvariant 𝔚.shufflings := h.process.consequenceInvariant

/-- **Prop. 5.3.**  The Bayesian posterior is consequence-invariant, provided the dataset is
determined by the past variables. -/
theorem World.posterior_consequenceInvariant (𝔚 : World Ω V) {D : Finset Ω}
    (hD : 𝔚.PastDetermined D) (𝔔 : QueryFamily Ω) :
    (𝔚.posterior D 𝔔).ConsequenceInvariant 𝔚.shufflings := by
  intro σ hσ q hq hσq
  have hD' : σ • D = D := 𝔚.smul_eq_of_pastDetermined hσ hD
  have e1 : (σ • q).2 ∩ (σ • q).1 ∩ D = σ • (q.2 ∩ q.1 ∩ D) := by
    rw [Finset.smul_finset_inter, Finset.smul_finset_inter, hD']; rfl
  have e2 : (σ • q).1 ∩ D = σ • (q.1 ∩ D) := by
    rw [Finset.smul_finset_inter, hD']; rfl
  show 𝔚.prior.prob (q.2 ∩ q.1 ∩ D) / 𝔚.prior.prob (q.1 ∩ D) =
    𝔚.prior.prob ((σ • q).2 ∩ (σ • q).1 ∩ D) / 𝔚.prior.prob ((σ • q).1 ∩ D)
  rw [e1, e2, hσ.1, hσ.1]

/-- **Prop. 5.3 for the strengthened group.**  The posterior is also invariant under shufflings
that move the model variables, provided the dataset is determined by the other past variables. -/
theorem World.posterior_consequenceInvariant_plus (𝔚 : World Ω V) {D : Finset Ω}
    (hD : 𝔚.forgetModel.PastDetermined D) (𝔔 : QueryFamily Ω) :
    (𝔚.posterior D 𝔔).ConsequenceInvariant 𝔚.shufflingsPlus := 𝔚.forgetModel.posterior_consequenceInvariant hD 𝔔

/-! ### An objective with the posterior as its unique minimiser (Req. 3.34) -/

omit [DecidableEq Ω] in
/-- The posterior does not depend on which variables are counted as past. -/
theorem World.posterior_forgetModel [DecidableEq Ω] (𝔚 : World Ω V) (D : Finset Ω)
    (𝔔 : QueryFamily Ω) : 𝔚.forgetModel.posterior D 𝔔 = 𝔚.posterior D 𝔔 := rfl

/-- Brier (squared-error) distance to the posterior, summed over **all** queries of the family. -/
noncomputable def fullBrier (𝔚 : World Ω V) (D : Finset Ω) (𝔔 : QueryFamily Ω)
    (Q : Predictor 𝔔) : ℚ :=
  ∑ᶠ q : {q // q ∈ 𝔔.queries}, (Q q - 𝔚.posterior D 𝔔 q) ^ 2

theorem fullBrier_forgetModel (𝔚 : World Ω V) (D : Finset Ω) (𝔔 : QueryFamily Ω) :
    fullBrier 𝔚.forgetModel D 𝔔 = fullBrier 𝔚 D 𝔔 := rfl

theorem fullBrier_nonneg (𝔚 : World Ω V) (D : Finset Ω) (Q : Predictor 𝔔) :
    0 ≤ fullBrier 𝔚 D 𝔔 Q := finsum_nonneg fun _ => sq_nonneg _

/-- Req. 3.34: `J(Q) = 0` iff `Q` is the posterior. -/
theorem fullBrier_eq_zero_iff (𝔚 : World Ω V) (D : Finset Ω) (Q : Predictor 𝔔) :
    fullBrier 𝔚 D 𝔔 Q = 0 ↔ Q = 𝔚.posterior D 𝔔 := by
  classical
  have : Fintype {q // q ∈ 𝔔.queries} := Fintype.ofFinite _
  unfold fullBrier
  rw [finsum_eq_sum_of_fintype, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
  constructor
  · intro h
    ext q
    have := h q (Finset.mem_univ q)
    exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp this)
  · rintro rfl q _
    simp

/-- Req. 5.4 (a) holds for this objective on every query family. -/
theorem fullBrier_objectiveInvariant (𝔚 : World Ω V) {D : Finset Ω}
    (hD : 𝔚.PastDetermined D) (𝔔 : QueryFamily Ω) :
    ObjectiveInvariant 𝔚.shufflings (fullBrier 𝔚 D 𝔔) := by
  intro σ hσ Q
  have hpost := 𝔚.posterior_consequenceInvariant hD 𝔔
  unfold fullBrier
  rw [← finsum_comp_equiv (𝔔.smulQueryEquiv σ) (f := fun q => (Q q - 𝔚.posterior D 𝔔 q) ^ 2)]
  refine finsum_congr fun q => ?_
  have : 𝔚.posterior D 𝔔 q = 𝔚.posterior D 𝔔 (𝔔.smulQueryEquiv σ q) :=
    hpost σ.1 hσ q.1 q.2 (QueryFamily.smul_mem σ.2 q.2)
  rw [this]
  rfl

end World

end Tier0
