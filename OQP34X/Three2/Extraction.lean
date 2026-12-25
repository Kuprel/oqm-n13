/-
New file for the scenario with three settings and two outcomes per party. The helper lemmas
`inner_proj_left'`, `inner_selfAdjoint_left`, `re_inner_self_eq_norm_sq'`, `norm_sq_mul_apply`,
`bobWordOp`, `bobWordOp_append_singleton` and `commute_bobWordOp` are copied from
`OQP34/Extraction.lean` (Copyright (c) 2026 Zayn Blore, Apache License 2.0), the last three
generalised from `Fin 3 × Fin 3` to arbitrary setting and outcome types; the proof of the
synchrony lemma, the squared-norm computation and the restriction to the closed span of
Bob-words follow the same file. That file says of its own source:

   The restriction to the closed span of Bob-words (the definition of `bobWordOp`, the invariance
   argument and the restricted operators) follows
   `exists_four_projections_of_synchronous_cqc_witnessF_zero`
   in Google DeepMind's formalization of Gao, Ji and Liu, arXiv:2609.18865
   (google-deepmind/formal-papers-2026, commit 74af66e, `ExactSlice.lean`, Apache License 2.0).

   Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minbo Gao, Zhengfeng Ji, Chenghua Liu,
   "Quantum Behaviors Are Not Semialgebraic", arXiv:2609.18865 (v1),
   https://arxiv.org/abs/2609.18865. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied.
-/
module

public import OQP34X.Three2.Witness
public import OQP34X.Three2.FourProjections
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-!
# From a commuting-operator correlation to four projections with scalar sum

Three settings, two outcomes. Write `P_x = E x 1` and `Q_y = F y 1`.

* `OQP34X.Three2.proj_apply_eq_of_sync` (Lemma S): synchrony at one setting pair `(x, y)` gives
  `E x a ψ = F y a ψ`.
* `OQP34X.norm_sq_eq_witnessF32` (Lemma V'): if `P_0 ψ = Q_0 ψ` and `P_1 ψ = Q_1 ψ` then
  `‖(P_0 + P_1 + P_2 + Q_2 - γ) ψ‖² = F(p, γ)`.
* `OQP34X.exists_four_projections_of_mem_gammaSet32_cqc` (Lemma E'): if `γ ∈ Γ(C_qc)` there are
  four projections with sum `γ` on a nonzero Hilbert space, namely `P_0, P_1, P_2` and
  `γ - P_0 - P_1 - P_2` restricted to the closed span of the vectors `W ψ`, `W` a product of
  Bob's projections.
* `OQP34X.gammaSet32_cqc_rational`: `Γ(C_qc) ⊆ ℚ`.
-/

@[expose] public section

noncomputable section

open CStarAlgebra ContinuousLinearMap
open scoped InnerProductSpace

namespace OQP34X

namespace Three2

/-! ### Operators -/

section Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem inner_proj_left' {Q : H →L[ℂ] H} (hQ : IsStarProjection Q) (u v : H) :
    ⟪Q u, v⟫_ℂ = ⟪u, Q v⟫_ℂ := by
  calc ⟪Q u, v⟫_ℂ
      = ⟪Q.adjoint u, v⟫_ℂ := by rw [hQ.isSelfAdjoint.adjoint_eq]
    _ = ⟪u, Q v⟫_ℂ := Q.adjoint_inner_left v u

theorem inner_selfAdjoint_left {Q : H →L[ℂ] H} (hQ : IsSelfAdjoint Q) (u v : H) :
    ⟪Q u, v⟫_ℂ = ⟪u, Q v⟫_ℂ := by
  calc ⟪Q u, v⟫_ℂ
      = ⟪Q.adjoint u, v⟫_ℂ := by rw [hQ.adjoint_eq]
    _ = ⟪u, Q v⟫_ℂ := Q.adjoint_inner_left v u

omit [CompleteSpace H] in
theorem re_inner_self_eq_norm_sq' (v : H) : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]; simp [sq]

/-- For commuting projections `P` and `Q`, `‖P Q ψ‖² = Re ⟪ψ, P Q ψ⟫`. -/
theorem norm_sq_mul_apply {P Q : H →L[ℂ] H} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hPQ : P * Q = Q * P) (ψ : H) : ‖(P * Q) ψ‖ ^ 2 = (⟪ψ, (P * Q) ψ⟫_ℂ).re := by
  rw [← re_inner_self_eq_norm_sq']
  congr 1
  have hPP : P * P = P := hP.isIdempotentElem.eq
  have hQQ : Q * Q = Q := hQ.isIdempotentElem.eq
  calc ⟪(P * Q) ψ, (P * Q) ψ⟫_ℂ
      = ⟪Q ψ, P (P (Q ψ))⟫_ℂ := inner_proj_left' hP (Q ψ) _
    _ = ⟪Q ψ, (P * Q) ψ⟫_ℂ := by
        rw [show P (P (Q ψ)) = (P * P) (Q ψ) from rfl, hPP]; rfl
    _ = ⟪Q ψ, Q (P ψ)⟫_ℂ := by rw [hPQ]; rfl
    _ = ⟪ψ, Q (Q (P ψ))⟫_ℂ := inner_proj_left' hQ ψ _
    _ = ⟪ψ, (P * Q) ψ⟫_ℂ := by
        rw [show Q (Q (P ψ)) = (Q * Q) (P ψ) from rfl, hQQ, hPQ]; rfl

/-- For a projection `Q`, `⟪Q u, Q v⟫ = ⟪u, Q v⟫`. -/
theorem inner_proj_proj {Q : H →L[ℂ] H} (hQ : IsStarProjection Q) (u v : H) :
    ⟪Q u, Q v⟫_ℂ = ⟪u, Q v⟫_ℂ := by
  calc ⟪Q u, Q v⟫_ℂ
      = ⟪u, Q (Q v)⟫_ℂ := inner_proj_left' hQ u (Q v)
    _ = ⟪u, (Q * Q) v⟫_ℂ := rfl
    _ = ⟪u, Q v⟫_ℂ := by rw [hQ.isIdempotentElem.eq]

/-- For self-adjoint `T` and a unit vector `ψ`,
`‖(T - γ) ψ‖² = Re ⟪T ψ, T ψ⟫ - 2 γ Re ⟪ψ, T ψ⟫ + γ²`. -/
theorem norm_sq_sub_smul_apply {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {ψ : H} (hψ : ‖ψ‖ = 1)
    (γ : ℝ) :
    ‖(T - (γ : ℂ) • (1 : H →L[ℂ] H)) ψ‖ ^ 2 =
      (⟪T ψ, T ψ⟫_ℂ).re - 2 * γ * (⟪ψ, T ψ⟫_ℂ).re + γ ^ 2 := by
  have hLψ : (T - (γ : ℂ) • (1 : H →L[ℂ] H)) ψ = T ψ - (γ : ℂ) • ψ := by
    rfl
  have e1 : ⟪T ψ, (γ : ℂ) • ψ⟫_ℂ = (γ : ℂ) * ⟪ψ, T ψ⟫_ℂ := by
    rw [inner_smul_right, inner_selfAdjoint_left hT]
  have e2 : ⟪(γ : ℂ) • ψ, T ψ⟫_ℂ = (γ : ℂ) * ⟪ψ, T ψ⟫_ℂ := by
    rw [inner_smul_left, Complex.conj_ofReal]
  have e3 : ⟪(γ : ℂ) • ψ, (γ : ℂ) • ψ⟫_ℂ = ((γ ^ 2 : ℝ) : ℂ) := by
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, hψ]
    push_cast; ring
  rw [← re_inner_self_eq_norm_sq', hLψ, inner_sub_left, inner_sub_right, inner_sub_right, e1,
    e2, e3]
  simp only [Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re]
  ring

end Operators

/-! ### Bob-words -/

section BobWords

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {Y B : Type*}

/-- The product `F_{w₁} ⋯ F_{wₙ}` of Bob's projections along a word `w`. -/
def bobWordOp (F : Y → B → H →L[ℂ] H) : List (Y × B) → H →L[ℂ] H
  | [] => 1
  | j :: w => F j.1 j.2 * bobWordOp F w

theorem bobWordOp_append_singleton (F : Y → B → H →L[ℂ] H) (w : List (Y × B)) (i : Y × B) :
    bobWordOp F (w ++ [i]) = bobWordOp F w * F i.1 i.2 := by
  induction w with
  | nil => simp [bobWordOp]
  | cons j w ih => simp [bobWordOp, ih, mul_assoc]

theorem bobWordOp_append_singleton_apply (F : Y → B → H →L[ℂ] H) (w : List (Y × B)) (y : Y)
    (b : B) (v : H) : bobWordOp F (w ++ [(y, b)]) v = bobWordOp F w (F y b v) := by
  have h := congrArg (fun T : H →L[ℂ] H => T v) (bobWordOp_append_singleton F w (y, b))
  exact h

theorem commute_bobWordOp {F : Y → B → H →L[ℂ] H} {T : H →L[ℂ] H}
    (hT : ∀ y b, T * F y b = F y b * T) :
    ∀ w : List (Y × B), T * bobWordOp F w = bobWordOp F w * T
  | [] => by simp [bobWordOp]
  | j :: w => by
    simp only [bobWordOp]
    calc T * (F j.1 j.2 * bobWordOp F w)
        = (T * F j.1 j.2) * bobWordOp F w := (mul_assoc _ _ _).symm
      _ = F j.1 j.2 * (T * bobWordOp F w) := by rw [hT, mul_assoc]
      _ = (F j.1 j.2 * bobWordOp F w) * T := by rw [commute_bobWordOp hT w, mul_assoc]

end BobWords

/-! ### Synchrony at one setting pair (Lemma S) -/

/-- Lemma S: if `p(a, b | x, y) = 0` for all `a ≠ b` at one setting pair `(x, y)`, then
`E x a ψ = F y a ψ` for every outcome `a`. -/
theorem proj_apply_eq_of_sync {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {X Y A : Type*} [Fintype A] {E : X → A → H →L[ℂ] H}
    {F : Y → A → H →L[ℂ] H} (hE : IsCompletePVMSystem H E) (hF : IsCompletePVMSystem H F)
    (hcomm : ∀ x y a b, E x a * F y b = F y b * E x a) (ψ : H) (x : X) (y : Y)
    (hsync : ∀ a b : A, a ≠ b → pvmCorrelationTable E F ψ x y a b = 0) (a : A) :
    E x a ψ = F y a ψ := by
  have hpE : ∀ x y a b, pvmCorrelationTable E F ψ x y a b = (⟪ψ, (E x a * F y b) ψ⟫_ℂ).re :=
    fun _ _ _ _ => rfl
  have hzero : ∀ a b, a ≠ b → (E x a * F y b) ψ = 0 := by
    intro a b hab
    have h := norm_sq_mul_apply (hE.1 x a) (hF.1 y b) (hcomm x y a b) ψ
    rw [← hpE, hsync a b hab] at h
    exact norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h)
  have hl : E x a ψ = ∑ b, (E x a * F y b) ψ := by
    calc E x a ψ = E x a ((∑ b, F y b) ψ) := by rw [hF.2.2 y]; rfl
      _ = ∑ b, (E x a * F y b) ψ := by rw [sum_apply, map_sum]; rfl
  have hr : F y a ψ = ∑ a', (E x a' * F y a) ψ := by
    calc F y a ψ = (∑ a', E x a') (F y a ψ) := by rw [hE.2.2 x]; rfl
      _ = ∑ a', (E x a' * F y a) ψ := by rw [sum_apply]; rfl
  rw [hl, hr, Finset.sum_eq_single a (fun b _ hb => hzero a b (Ne.symm hb)) (by simp),
    Finset.sum_eq_single a (fun b _ hb => hzero b a hb) (by simp)]

/-! ### Restriction to an invariant subspace -/

section Restrict

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The restriction of `T` to a subspace `K` that it leaves invariant. -/
def restrictCLM (K : Submodule ℂ H) (T : H →L[ℂ] H) (hT : ∀ v ∈ K, T v ∈ K) : K →L[ℂ] K :=
  { toFun := fun v ↦ ⟨T v.1, hT v.1 v.2⟩
    map_add' := fun u v ↦ Subtype.ext (T.map_add u.1 v.1)
    map_smul' := fun c v ↦ Subtype.ext (T.map_smul c v.1)
    cont := (T.continuous.comp continuous_subtypeVal).subtype_mk _ }

omit [CompleteSpace H] in
theorem restrictCLM_apply (K : Submodule ℂ H) (T : H →L[ℂ] H) (hT : ∀ v ∈ K, T v ∈ K)
    (v : K) : (restrictCLM K T hT v : H) = T v := rfl

/-- A self-adjoint operator that leaves `K` invariant and is idempotent on `K` restricts to a
projection of `K`. -/
theorem isStarProjection_restrictCLM {K : Submodule ℂ H} [CompleteSpace K] {T : H →L[ℂ] H}
    (hT : ∀ v ∈ K, T v ∈ K) (hsa : IsSelfAdjoint T) (hidem : ∀ v ∈ K, T (T v) = T v) :
    IsStarProjection (restrictCLM K T hT) := by
  refine ⟨?_, ?_⟩
  · change restrictCLM K T hT * restrictCLM K T hT = restrictCLM K T hT
    ext1 v
    apply Subtype.ext
    exact hidem v.1 v.2
  · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    ext1 v; apply ext_inner_left ℂ; intro u
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact inner_selfAdjoint_left hsa u.1 v.1

/-- Four self-adjoint operators that leave `K` invariant, are idempotent on `K` and sum to `c` on
`K` restrict to four projections of `K` with sum `c`. -/
theorem exists_four_projections_of_restrict (K : Submodule ℂ H) [CompleteSpace K]
    {A0 A1 A2 A3 : H →L[ℂ] H}
    (h0 : ∀ v ∈ K, A0 v ∈ K) (h1 : ∀ v ∈ K, A1 v ∈ K) (h2 : ∀ v ∈ K, A2 v ∈ K)
    (h3 : ∀ v ∈ K, A3 v ∈ K)
    (hsa0 : IsSelfAdjoint A0) (hsa1 : IsSelfAdjoint A1) (hsa2 : IsSelfAdjoint A2)
    (hsa3 : IsSelfAdjoint A3)
    (hid0 : ∀ v ∈ K, A0 (A0 v) = A0 v) (hid1 : ∀ v ∈ K, A1 (A1 v) = A1 v)
    (hid2 : ∀ v ∈ K, A2 (A2 v) = A2 v) (hid3 : ∀ v ∈ K, A3 (A3 v) = A3 v)
    {c : ℂ} (hsum : ∀ v ∈ K, A0 v + A1 v + A2 v + A3 v = c • v) :
    ∃ P : Fin 4 → K →L[ℂ] K,
      (∀ i, IsStarProjection (P i)) ∧ ∑ i, P i = c • (1 : K →L[ℂ] K) := by
  refine ⟨![restrictCLM K A0 h0, restrictCLM K A1 h1, restrictCLM K A2 h2,
    restrictCLM K A3 h3], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact isStarProjection_restrictCLM h0 hsa0 hid0
    · exact isStarProjection_restrictCLM h1 hsa1 hid1
    · exact isStarProjection_restrictCLM h2 hsa2 hid2
    · exact isStarProjection_restrictCLM h3 hsa3 hid3
  · ext1 v
    apply Subtype.ext
    have hlhs : ((∑ i, (![restrictCLM K A0 h0, restrictCLM K A1 h1, restrictCLM K A2 h2,
        restrictCLM K A3 h3] : Fin 4 → K →L[ℂ] K) i) v).1 =
        A0 v.1 + A1 v.1 + A2 v.1 + A3 v.1 := by
      rw [Fin.sum_univ_four]; rfl
    exact hlhs.trans (hsum v.1 v.2)

end Restrict

end Three2

/-! ### The witness as a squared norm (Lemma V') -/

/-- If `E 0 1 ψ = F 0 1 ψ` and `E 1 1 ψ = F 1 1 ψ` for the unit vector `ψ`, the witness of the
correlation is `‖(E 0 1 + E 1 1 + E 2 1 + F 2 1 - γ) ψ‖²`. -/
theorem norm_sq_eq_witnessF32 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {E F : Fin 3 → Fin 2 → H →L[ℂ] H} (hE : IsCompletePVMSystem H E)
    (hF : IsCompletePVMSystem H F) (hcomm : ∀ x y a b, E x a * F y b = F y b * E x a)
    {ψ : H} (hψ : ‖ψ‖ = 1) (h0 : E 0 1 ψ = F 0 1 ψ) (h1 : E 1 1 ψ = F 1 1 ψ) (γ : ℝ) :
    ‖((E 0 1 + E 1 1 + E 2 1 + F 2 1) - (γ : ℂ) • (1 : H →L[ℂ] H)) ψ‖ ^ 2 =
      witnessF32 (pvmCorrelationTable E F ψ) γ := by
  -- marginals
  have hmarg : ∀ x a, (⟪ψ, E x a ψ⟫_ℂ).re = ∑ b, pvmCorrelationTable E F ψ x 0 a b := by
    intro x a
    have : E x a ψ = ∑ b, (E x a * F 0 b) ψ := by
      calc E x a ψ = E x a ((∑ b, F 0 b) ψ) := by rw [hF.2.2 0]; rfl
        _ = ∑ b, (E x a * F 0 b) ψ := by rw [sum_apply, map_sum]; rfl
    rw [this, inner_sum, Complex.re_sum]; rfl
  have hmargB : ∀ y b, (⟪ψ, F y b ψ⟫_ℂ).re = ∑ a, pvmCorrelationTable E F ψ 0 y a b := by
    intro y b
    have : F y b ψ = ∑ a, (E 0 a * F y b) ψ := by
      calc F y b ψ = (∑ a, E 0 a) (F y b ψ) := by rw [hE.2.2 0]; rfl
        _ = ∑ a, (E 0 a * F y b) ψ := by rw [sum_apply]; rfl
    rw [this, inner_sum, Complex.re_sum]; rfl
  -- mixed terms
  have hEF : ∀ x y a b, (⟪E x a ψ, F y b ψ⟫_ℂ).re = pvmCorrelationTable E F ψ x y a b := by
    intro x y a b
    calc (⟪E x a ψ, F y b ψ⟫_ℂ).re
        = (⟪ψ, E x a (F y b ψ)⟫_ℂ).re := by rw [Three2.inner_proj_left' (hE.1 x a)]
      _ = pvmCorrelationTable E F ψ x y a b := rfl
  have hFE : ∀ x y a b, (⟪F y b ψ, E x a ψ⟫_ℂ).re = pvmCorrelationTable E F ψ x y a b := by
    intro x y a b
    calc (⟪F y b ψ, E x a ψ⟫_ℂ).re
        = (⟪ψ, F y b (E x a ψ)⟫_ℂ).re := by rw [Three2.inner_proj_left' (hF.1 y b)]
      _ = (⟪ψ, (F y b * E x a) ψ⟫_ℂ).re := rfl
      _ = (⟪ψ, (E x a * F y b) ψ⟫_ℂ).re := by rw [hcomm x y a b]
      _ = pvmCorrelationTable E F ψ x y a b := rfl
  -- the sixteen terms of `⟪S ψ, S ψ⟫`
  have d00 : (⟪E 0 1 ψ, E 0 1 ψ⟫_ℂ).re = ∑ b, pvmCorrelationTable E F ψ 0 0 1 b := by
    rw [Three2.inner_proj_proj (hE.1 0 1), hmarg 0 1]
  have d11 : (⟪E 1 1 ψ, E 1 1 ψ⟫_ℂ).re = ∑ b, pvmCorrelationTable E F ψ 1 0 1 b := by
    rw [Three2.inner_proj_proj (hE.1 1 1), hmarg 1 1]
  have d22 : (⟪E 2 1 ψ, E 2 1 ψ⟫_ℂ).re = ∑ b, pvmCorrelationTable E F ψ 2 0 1 b := by
    rw [Three2.inner_proj_proj (hE.1 2 1), hmarg 2 1]
  have d33 : (⟪F 2 1 ψ, F 2 1 ψ⟫_ℂ).re = ∑ a, pvmCorrelationTable E F ψ 0 2 a 1 := by
    rw [Three2.inner_proj_proj (hF.1 2 1), hmargB 2 1]
  have c01 : (⟪E 0 1 ψ, E 1 1 ψ⟫_ℂ).re = pvmCorrelationTable E F ψ 1 0 1 1 := by
    rw [h0]; exact hFE 1 0 1 1
  have c10 : (⟪E 1 1 ψ, E 0 1 ψ⟫_ℂ).re = pvmCorrelationTable E F ψ 1 0 1 1 := by
    rw [h0]; exact hEF 1 0 1 1
  have c02 : (⟪E 0 1 ψ, E 2 1 ψ⟫_ℂ).re = pvmCorrelationTable E F ψ 2 0 1 1 := by
    rw [h0]; exact hFE 2 0 1 1
  have c20 : (⟪E 2 1 ψ, E 0 1 ψ⟫_ℂ).re = pvmCorrelationTable E F ψ 2 0 1 1 := by
    rw [h0]; exact hEF 2 0 1 1
  have c12 : (⟪E 1 1 ψ, E 2 1 ψ⟫_ℂ).re = pvmCorrelationTable E F ψ 2 1 1 1 := by
    rw [h1]; exact hFE 2 1 1 1
  have c21 : (⟪E 2 1 ψ, E 1 1 ψ⟫_ℂ).re = pvmCorrelationTable E F ψ 2 1 1 1 := by
    rw [h1]; exact hEF 2 1 1 1
  have c03 : (⟪E 0 1 ψ, F 2 1 ψ⟫_ℂ).re = pvmCorrelationTable E F ψ 0 2 1 1 := hEF 0 2 1 1
  have c30 : (⟪F 2 1 ψ, E 0 1 ψ⟫_ℂ).re = pvmCorrelationTable E F ψ 0 2 1 1 := hFE 0 2 1 1
  have c13 : (⟪E 1 1 ψ, F 2 1 ψ⟫_ℂ).re = pvmCorrelationTable E F ψ 1 2 1 1 := hEF 1 2 1 1
  have c31 : (⟪F 2 1 ψ, E 1 1 ψ⟫_ℂ).re = pvmCorrelationTable E F ψ 1 2 1 1 := hFE 1 2 1 1
  have c23 : (⟪E 2 1 ψ, F 2 1 ψ⟫_ℂ).re = pvmCorrelationTable E F ψ 2 2 1 1 := hEF 2 2 1 1
  have c32 : (⟪F 2 1 ψ, E 2 1 ψ⟫_ℂ).re = pvmCorrelationTable E F ψ 2 2 1 1 := hFE 2 2 1 1
  -- first and second moments
  have hT1 : (⟪ψ, E 0 1 ψ + E 1 1 ψ + E 2 1 ψ + F 2 1 ψ⟫_ℂ).re =
      Three2.m1 (pvmCorrelationTable E F ψ) := by
    have e : (⟪ψ, E 0 1 ψ + E 1 1 ψ + E 2 1 ψ + F 2 1 ψ⟫_ℂ).re =
        (⟪ψ, E 0 1 ψ⟫_ℂ).re + (⟪ψ, E 1 1 ψ⟫_ℂ).re + (⟪ψ, E 2 1 ψ⟫_ℂ).re +
          (⟪ψ, F 2 1 ψ⟫_ℂ).re := by
      simp only [inner_add_right, Complex.add_re]
    rw [e, hmarg 0 1, hmarg 1 1, hmarg 2 1, hmargB 2 1]
    rfl
  have hTT : (⟪E 0 1 ψ + E 1 1 ψ + E 2 1 ψ + F 2 1 ψ,
      E 0 1 ψ + E 1 1 ψ + E 2 1 ψ + F 2 1 ψ⟫_ℂ).re =
      Three2.m2 (pvmCorrelationTable E F ψ) := by
    simp only [inner_add_left, inner_add_right, Complex.add_re, Three2.m2, Three2.m1]
    linarith [d00, d11, d22, d33, c01, c10, c02, c20, c12, c21, c03, c30, c13, c31, c23, c32]
  -- assemble
  have hTsa : IsSelfAdjoint (E 0 1 + E 1 1 + E 2 1 + F 2 1) :=
    (((hE.1 0 1).isSelfAdjoint.add (hE.1 1 1).isSelfAdjoint).add (hE.1 2 1).isSelfAdjoint).add
      (hF.1 2 1).isSelfAdjoint
  have hTψ : (E 0 1 + E 1 1 + E 2 1 + F 2 1) ψ = E 0 1 ψ + E 1 1 ψ + E 2 1 ψ + F 2 1 ψ := by
    rfl
  rw [Three2.norm_sq_sub_smul_apply hTsa hψ γ, hTψ, hTT, hT1]
  unfold witnessF32
  ring

/-! ### Extraction (Lemma E') -/

/-- If `γ ∈ Γ(C_qc)`, there are four projections with sum `γ` on a nonzero complex Hilbert
space. -/
theorem exists_four_projections_of_mem_gammaSet32_cqc {γ : ℝ}
    (hγ : γ ∈ gammaSet32 (CommutingOperatorCorrelations (Fin 3) (Fin 3) (Fin 2) (Fin 2))) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (_ : Nontrivial K) (P : Fin 4 → K →L[ℂ] K),
      (∀ i, IsStarProjection (P i)) ∧ ∑ i, P i = (γ : ℂ) • (1 : K →L[ℂ] K) := by
  obtain ⟨p, hp, hsync, hwit⟩ := hγ
  obtain ⟨H, _, _, _, E, F, ψ, hE, hF, hcomm, hψ, rfl⟩ := hp
  -- Step 1: synchrony at `(0, 0)` and `(1, 1)` gives `E 0 a ψ = F 0 a ψ`, `E 1 a ψ = F 1 a ψ`.
  have h0 : E 0 1 ψ = F 0 1 ψ := Three2.proj_apply_eq_of_sync hE hF hcomm ψ 0 0 hsync.1 1
  have h1 : E 1 1 ψ = F 1 1 ψ := Three2.proj_apply_eq_of_sync hE hF hcomm ψ 1 1 hsync.2 1
  -- Step 2: `(E 0 1 + E 1 1 + E 2 1 + F 2 1) ψ = γ ψ`.
  have hnorm := norm_sq_eq_witnessF32 hE hF hcomm hψ h0 h1 γ
  have hLψ0 : ((E 0 1 + E 1 1 + E 2 1 + F 2 1) - (γ : ℂ) • (1 : H →L[ℂ] H)) ψ = 0 := by
    rw [hwit] at hnorm
    exact norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hnorm)
  have hSψ : E 0 1 ψ + E 1 1 ψ + E 2 1 ψ + F 2 1 ψ = (γ : ℂ) • ψ := by
    have h : (E 0 1 ψ + E 1 1 ψ + E 2 1 ψ + F 2 1 ψ) - (γ : ℂ) • ψ = 0 := by
      exact hLψ0
    exact sub_eq_zero.mp h
  -- Step 3: `Tfull = γ - E 0 1 - E 1 1 - E 2 1` commutes with Bob and sends `ψ` to `F 2 1 ψ`.
  set Tfull : H →L[ℂ] H := (γ : ℂ) • (1 : H →L[ℂ] H) - E 0 1 - E 1 1 - E 2 1 with hTfull
  have hTapply : ∀ v : H, Tfull v = (γ : ℂ) • v - E 0 1 v - E 1 1 v - E 2 1 v := by
    intro v
    rfl
  have hTcomm : ∀ y b, Tfull * F y b = F y b * Tfull := by
    intro y b
    rw [hTfull]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hcomm]
  have hTsa : IsSelfAdjoint Tfull := by
    have hγ' : IsSelfAdjoint (γ : ℂ) := by
      exact Complex.conj_ofReal γ
    rw [hTfull]
    exact (((IsSelfAdjoint.smul hγ' (IsSelfAdjoint.one _)).sub (hE.1 0 1).isSelfAdjoint).sub
      (hE.1 1 1).isSelfAdjoint).sub (hE.1 2 1).isSelfAdjoint
  have hTψ : Tfull ψ = F 2 1 ψ := by
    rw [hTapply ψ, ← hSψ]; abel
  have hTR : ∀ R : H →L[ℂ] H, Tfull * R = R * Tfull → Tfull (R ψ) = R (F 2 1 ψ) := by
    intro R hR
    calc Tfull (R ψ) = (Tfull * R) ψ := rfl
      _ = (R * Tfull) ψ := by rw [hR]
      _ = R (Tfull ψ) := rfl
      _ = R (F 2 1 ψ) := by rw [hTψ]
  -- Step 4: the closed span of Bob-words.
  let D : Submodule ℂ H := Submodule.span ℂ (Set.range fun w : List (Fin 3 × Fin 2) ↦
    Three2.bobWordOp F w ψ)
  let K_sub : Submodule ℂ H := D.topologicalClosure
  let _ : CompleteSpace K_sub := D.isClosed_topologicalClosure.completeSpace_coe
  have hψ_mem : ψ ∈ K_sub :=
    D.le_topologicalClosure (Submodule.subset_span ⟨[], by simp [Three2.bobWordOp]⟩)
  have hnt : Nontrivial K_sub := ⟨⟨⟨ψ, hψ_mem⟩, 0, fun h ↦ by
    have hz : ψ = 0 := congrArg Subtype.val h
    rw [hz, norm_zero] at hψ; norm_num at hψ⟩⟩
  have hword_mem : ∀ w : List (Fin 3 × Fin 2), Three2.bobWordOp F w ψ ∈ K_sub := fun w =>
    D.le_topologicalClosure (Submodule.subset_span ⟨w, rfl⟩)
  have hW : ∀ (w : List (Fin 3 × Fin 2)) (y : Fin 3) (b : Fin 2),
      Three2.bobWordOp F w (F y b ψ) ∈ K_sub := by
    intro w y b
    rw [← Three2.bobWordOp_append_singleton_apply F w y b ψ]
    exact hword_mem _
  -- an operator that maps every `W ψ` into the closed span leaves the closed span invariant
  have hinv : ∀ T : H →L[ℂ] H,
      (∀ w : List (Fin 3 × Fin 2), T (Three2.bobWordOp F w ψ) ∈ K_sub) →
      ∀ v ∈ K_sub, T v ∈ K_sub := by
    intro T hT
    have hgen : Set.range (fun w : List (Fin 3 × Fin 2) ↦ Three2.bobWordOp F w ψ) ⊆
        (K_sub.comap T.toLinearMap : Set H) := by
      rintro _ ⟨w, rfl⟩
      change T (Three2.bobWordOp F w ψ) ∈ K_sub
      exact hT w
    exact D.topologicalClosure_minimal (Submodule.span_le.mpr hgen)
      (D.isClosed_topologicalClosure.preimage T.continuous)
  have hmove : ∀ (x : Fin 3) (w : List (Fin 3 × Fin 2)),
      E x 1 (Three2.bobWordOp F w ψ) = Three2.bobWordOp F w (E x 1 ψ) := by
    intro x w
    calc E x 1 (Three2.bobWordOp F w ψ) = (E x 1 * Three2.bobWordOp F w) ψ := rfl
      _ = (Three2.bobWordOp F w * E x 1) ψ := by
          rw [Three2.commute_bobWordOp (F := F) (T := E x 1) (fun y b => hcomm x y 1 b) w]
      _ = Three2.bobWordOp F w (E x 1 ψ) := rfl
  have hE0_inv : ∀ v ∈ K_sub, E 0 1 v ∈ K_sub := hinv (E 0 1) fun w => by
    rw [hmove 0 w, h0]; exact hW w 0 1
  have hE1_inv : ∀ v ∈ K_sub, E 1 1 v ∈ K_sub := hinv (E 1 1) fun w => by
    rw [hmove 1 w, h1]; exact hW w 1 1
  have hT_inv : ∀ v ∈ K_sub, Tfull v ∈ K_sub := hinv Tfull fun w => by
    rw [hTR _ (Three2.commute_bobWordOp hTcomm w)]; exact hW w 2 1
  have hE2_inv : ∀ v ∈ K_sub, E 2 1 v ∈ K_sub := by
    intro v hv
    have h : E 2 1 v = (γ : ℂ) • v - E 0 1 v - E 1 1 v - Tfull v := by
      rw [hTapply v]; abel
    rw [h]
    exact K_sub.sub_mem (K_sub.sub_mem (K_sub.sub_mem (K_sub.smul_mem _ hv) (hE0_inv v hv))
      (hE1_inv v hv)) (hT_inv v hv)
  -- Step 5: `Tfull` is idempotent on the closed span.
  have hidem_word : ∀ w : List (Fin 3 × Fin 2),
      Tfull (Tfull (Three2.bobWordOp F w ψ)) = Tfull (Three2.bobWordOp F w ψ) := by
    intro w
    have hTW : Tfull * Three2.bobWordOp F w = Three2.bobWordOp F w * Tfull :=
      Three2.commute_bobWordOp hTcomm w
    have hTW2 : Tfull * (Three2.bobWordOp F w * F 2 1) =
        (Three2.bobWordOp F w * F 2 1) * Tfull := by
      calc Tfull * (Three2.bobWordOp F w * F 2 1)
          = (Tfull * Three2.bobWordOp F w) * F 2 1 := (mul_assoc _ _ _).symm
        _ = (Three2.bobWordOp F w * Tfull) * F 2 1 := by rw [hTW]
        _ = Three2.bobWordOp F w * (Tfull * F 2 1) := mul_assoc _ _ _
        _ = Three2.bobWordOp F w * (F 2 1 * Tfull) := by rw [hTcomm 2 1]
        _ = (Three2.bobWordOp F w * F 2 1) * Tfull := (mul_assoc _ _ _).symm
    have e1 : Tfull (Three2.bobWordOp F w ψ) = Three2.bobWordOp F w (F 2 1 ψ) := hTR _ hTW
    have e2 : Tfull ((Three2.bobWordOp F w * F 2 1) ψ) =
        (Three2.bobWordOp F w * F 2 1) (F 2 1 ψ) := hTR _ hTW2
    have hFF : F 2 1 (F 2 1 ψ) = F 2 1 ψ := by
      change (F 2 1 * F 2 1) ψ = F 2 1 ψ
      rw [(hF.1 2 1).isIdempotentElem.eq]
    calc Tfull (Tfull (Three2.bobWordOp F w ψ))
        = Tfull (Three2.bobWordOp F w (F 2 1 ψ)) := by rw [e1]
      _ = Tfull ((Three2.bobWordOp F w * F 2 1) ψ) := rfl
      _ = (Three2.bobWordOp F w * F 2 1) (F 2 1 ψ) := e2
      _ = Three2.bobWordOp F w (F 2 1 (F 2 1 ψ)) := rfl
      _ = Three2.bobWordOp F w (F 2 1 ψ) := by rw [hFF]
      _ = Tfull (Three2.bobWordOp F w ψ) := e1.symm
  have hidem : ∀ v ∈ K_sub, Tfull (Tfull v) = Tfull v := by
    have hgen : Set.range (fun w : List (Fin 3 × Fin 2) ↦ Three2.bobWordOp F w ψ) ⊆
        (LinearMap.ker (Tfull * Tfull - Tfull).toLinearMap : Set H) := by
      rintro _ ⟨w, rfl⟩
      change Tfull (Tfull (Three2.bobWordOp F w ψ)) - Tfull (Three2.bobWordOp F w ψ) = 0
      rw [hidem_word w, sub_self]
    have hle : ∀ v ∈ K_sub, (Tfull * Tfull - Tfull) v = 0 :=
      D.topologicalClosure_minimal (Submodule.span_le.mpr hgen)
        (isClosed_singleton.preimage (Tfull * Tfull - Tfull).continuous)
    intro v hv
    have h : Tfull (Tfull v) - Tfull v = 0 := hle v hv
    exact sub_eq_zero.mp h
  -- Step 6: the four restrictions.
  have hidE : ∀ x : Fin 3, ∀ v ∈ K_sub, E x 1 (E x 1 v) = E x 1 v := by
    intro x v _
    change (E x 1 * E x 1) v = E x 1 v
    rw [(hE.1 x 1).isIdempotentElem.eq]
  have hsumK : ∀ v ∈ K_sub, E 0 1 v + E 1 1 v + E 2 1 v + Tfull v = (γ : ℂ) • v := by
    intro v _
    rw [hTapply v]; abel
  obtain ⟨P, hP, hPsum⟩ := Three2.exists_four_projections_of_restrict K_sub
    hE0_inv hE1_inv hE2_inv hT_inv (hE.1 0 1).isSelfAdjoint (hE.1 1 1).isSelfAdjoint
    (hE.1 2 1).isSelfAdjoint hTsa (hidE 0) (hidE 1) (hidE 2) hidem hsumK
  exact ⟨K_sub, inferInstance, inferInstance, inferInstance, hnt, P, hP, hPsum⟩

/-- `Γ(C_qc) ⊆ ℚ`. -/
theorem gammaSet32_cqc_rational {γ : ℝ}
    (hγ : γ ∈ gammaSet32 (CommutingOperatorCorrelations (Fin 3) (Fin 3) (Fin 2) (Fin 2))) :
    ∃ q : ℚ, γ = q := by
  obtain ⟨K, _, _, _, _, P, hP, hsum⟩ := exists_four_projections_of_mem_gammaSet32_cqc hγ
  exact four_projections_sum_rational P hP hsum

end OQP34X
