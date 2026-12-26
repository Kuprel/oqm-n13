/-
Adapted from `OQP34/Extraction.lean` of Zayn Blore's oqp34-lean
(Copyright (c) 2026 Zayn Blore, released under the Apache License 2.0), which in turn adapts
`ExactSlice.lean` of Google DeepMind's formalization of Gao, Ji and Liu, arXiv:2609.18865
(google-deepmind/formal-papers-2026, commit 74af66e, Apache License 2.0). That formalization
carries this notice:

   Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minbo Gao, Zhengfeng Ji, Chenghua Liu,
   "Quantum Behaviors Are Not Semialgebraic", arXiv:2609.18865 (v1),
   https://arxiv.org/abs/2609.18865. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied.

What is new: the helper lemmas (`bobWordOp`, `commute_bobWordOp`, `weightedOp`, its cubic
identity) are restated for an arbitrary setting type; synchrony is used at the setting pair
`(0, 0)` only; the operator relation is `A_0 + A_1 + B_1 = γ` on `ψ`, with Bob's unsynchronised
operator `B_1` as the third arm; the third operator of the γ-triple is `γ - A_0 - A_1`
restricted to the closed span of Bob-words, whose cubic identity comes from
`(γ - A_0 - A_1) (R ψ) = R (B_1 ψ)` for every `R` commuting with `A_0` and `A_1`.
-/
module

public import OQP34.Extraction
public import OQP34.Rationality
public import OQP34X.Two3.Witness

/-!
# Two settings, three outcomes: from a commuting-operator correlation to a γ-triple

`OQP34X.exists_gammaTriple_of_mem_gammaSet23_cqc` and `OQP34X.gammaSet23_cqc_rational`
(Lemmas S, V, E and Q of `PROOF.md`).
-/

@[expose] public section

noncomputable section

open CStarAlgebra ContinuousLinearMap
open scoped InnerProductSpace

namespace OQP34X

/-! ### Bob-words and weighted operators, for any setting type -/

section BobWords

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : Type*}

/-- The product of Bob's projections along a word. -/
def bobWordOp (F : S → OQP34.Outcome → H →L[ℂ] H) :
    List (S × OQP34.Outcome) → H →L[ℂ] H
  | [] => 1
  | j :: w => F j.1 j.2 * bobWordOp F w

theorem bobWordOp_append_singleton (F : S → OQP34.Outcome → H →L[ℂ] H)
    (w : List (S × OQP34.Outcome)) (i : S × OQP34.Outcome) :
    bobWordOp F (w ++ [i]) = bobWordOp F w * F i.1 i.2 := by
  induction w with
  | nil => simp [bobWordOp]
  | cons j w ih => simp [bobWordOp, ih, mul_assoc]

theorem commute_bobWordOp {F : S → OQP34.Outcome → H →L[ℂ] H} {T : H →L[ℂ] H}
    (hT : ∀ y b, T * F y b = F y b * T) :
    ∀ w : List (S × OQP34.Outcome), T * bobWordOp F w = bobWordOp F w * T
  | [] => by simp [bobWordOp]
  | j :: w => by
    simp only [bobWordOp]
    calc T * (F j.1 j.2 * bobWordOp F w)
        = (T * F j.1 j.2) * bobWordOp F w := (mul_assoc _ _ _).symm
      _ = F j.1 j.2 * (T * bobWordOp F w) := by rw [hT, mul_assoc]
      _ = (F j.1 j.2 * bobWordOp F w) * T := by rw [commute_bobWordOp hT w, mul_assoc]

/-- If `a` commutes with `r` and with `s`, it commutes with `r * s`. -/
theorem comm_mul_of_comm {a r s : H →L[ℂ] H} (h1 : a * r = r * a) (h2 : a * s = s * a) :
    a * (r * s) = (r * s) * a := by
  calc a * (r * s) = (a * r) * s := (mul_assoc _ _ _).symm
    _ = r * (a * s) := by rw [h1, mul_assoc]
    _ = (r * s) * a := by rw [h2, mul_assoc]

end BobWords

section Spectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S : Type*}

/-- `A_x = Σ_a a E_{x,a}`. -/
def weightedOp (E : S → OQP34.Outcome → H →L[ℂ] H) (x : S) : H →L[ℂ] H :=
  ∑ a, (OQP34.wt a : ℂ) • E x a

theorem isSelfAdjoint_weightedOp {E : S → OQP34.Outcome → H →L[ℂ] H}
    (hE : IsCompletePVMSystem H E) (x : S) : IsSelfAdjoint (weightedOp E x) := by
  unfold weightedOp
  refine isSelfAdjoint_sum _ fun a _ => ?_
  refine IsSelfAdjoint.smul ?_ (hE.1 x a).isSelfAdjoint
  rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]

theorem weightedOp_mul_proj {E : S → OQP34.Outcome → H →L[ℂ] H}
    (hE : IsCompletePVMSystem H E) (x : S) (a' : OQP34.Outcome) :
    weightedOp E x * E x a' = (OQP34.wt a' : ℂ) • E x a' := by
  unfold weightedOp
  rw [Finset.sum_mul, Finset.sum_eq_single a']
  · rw [smul_mul_assoc, (hE.1 x a').isIdempotentElem.eq]
  · intro b _ hb
    rw [smul_mul_assoc, hE.2.1 x b a' hb, smul_zero]
  · simp

/-- The cubic identity with the factors in the order `(A - 2)(A - 1) A`. -/
theorem weightedOp_cubic_rev {E : S → OQP34.Outcome → H →L[ℂ] H}
    (hE : IsCompletePVMSystem H E) (x : S) :
    (weightedOp E x - 2) * (weightedOp E x - 1) * weightedOp E x = 0 := by
  set A := weightedOp E x
  have hsum : ∑ a, E x a = 1 := hE.2.2 x
  have hterm : ∀ a, (A - 2) * (A - 1) * A * E x a = 0 := by
    intro a
    have h1 : A * E x a = (OQP34.wt a : ℂ) • E x a := weightedOp_mul_proj hE x a
    have h2 : (A - 2) * E x a = ((OQP34.wt a : ℂ) - 2) • E x a := by
      rw [sub_mul, h1, sub_smul, two_mul, two_smul]
    have h3 : (A - 1) * E x a = ((OQP34.wt a : ℂ) - 1) • E x a := by
      rw [sub_mul, h1, sub_smul, one_mul, one_smul]
    calc (A - 2) * (A - 1) * A * E x a
        = (A - 2) * (A - 1) * (A * E x a) := by rw [mul_assoc]
      _ = (OQP34.wt a : ℂ) • ((A - 2) * ((A - 1) * E x a)) := by
          rw [h1, mul_smul_comm, mul_assoc]
      _ = (OQP34.wt a : ℂ) • (((OQP34.wt a : ℂ) - 1) • ((A - 2) * E x a)) := by
          rw [h3, mul_smul_comm]
      _ = ((OQP34.wt a : ℂ) * ((OQP34.wt a : ℂ) - 1) * ((OQP34.wt a : ℂ) - 2)) • E x a := by
          rw [h2, smul_smul, smul_smul]
      _ = 0 := by
          have : (OQP34.wt a : ℂ) * ((OQP34.wt a : ℂ) - 1) * ((OQP34.wt a : ℂ) - 2) = 0 := by
            fin_cases a <;> simp [OQP34.wt]
          rw [this, zero_smul]
  calc (A - 2) * (A - 1) * A
      = (A - 2) * (A - 1) * A * ∑ a, E x a := by rw [hsum, mul_one]
    _ = ∑ a, (A - 2) * (A - 1) * A * E x a := Finset.mul_sum _ _ _
    _ = 0 := Finset.sum_eq_zero fun a _ => hterm a

omit [CompleteSpace H] in
/-- An operator commuting with all of Bob's projections commutes with his weighted
operators. -/
theorem mul_weightedOp_comm {F : S → OQP34.Outcome → H →L[ℂ] H} {T : H →L[ℂ] H}
    (hT : ∀ y b, T * F y b = F y b * T) (y : S) :
    T * weightedOp F y = weightedOp F y * T := by
  unfold weightedOp
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, hT]

/-- `A_x (A_x ψ) = Σ_a a² E_{x,a} ψ`. -/
theorem weightedOp_apply_apply {E : S → OQP34.Outcome → H →L[ℂ] H}
    (hE : IsCompletePVMSystem H E) (x : S) (ψ : H) :
    weightedOp E x (weightedOp E x ψ) =
      ∑ a, (OQP34.wt a : ℂ) • ((OQP34.wt a : ℂ) • E x a ψ) := by
  have h1 : weightedOp E x ψ = ∑ a, (OQP34.wt a : ℂ) • E x a ψ := by
    simp only [weightedOp, sum_apply, smul_apply]
  rw [h1, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul]
  rw [show weightedOp E x (E x a ψ) = (weightedOp E x * E x a) ψ from rfl,
    weightedOp_mul_proj hE x a, smul_apply]

end Spectrum

/-! ### The witness as a squared norm -/

/-- Lemma V: if Alice's and Bob's weighted operators at setting `0` agree on the unit vector
`ψ`, the witness of the correlation is `‖(A_0 + A_1 + B_1 - γ) ψ‖²`. -/
theorem norm_sq_eq_witnessF23 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {E F : Fin 2 → OQP34.Outcome → H →L[ℂ] H}
    (hE : IsCompletePVMSystem H E) (hF : IsCompletePVMSystem H F)
    (hcomm : ∀ x y a b, E x a * F y b = F y b * E x a) {ψ : H} (hψ : ‖ψ‖ = 1)
    (h0 : weightedOp E 0 ψ = weightedOp F 0 ψ) (γ : ℝ) :
    ‖((weightedOp E 0 + weightedOp E 1 + weightedOp F 1) -
        (γ : ℂ) • (1 : H →L[ℂ] H)) ψ‖ ^ 2 =
      witnessF23 (pvmCorrelationTable E F ψ) γ := by
  have hAsa : ∀ x, IsSelfAdjoint (weightedOp E x) := isSelfAdjoint_weightedOp hE
  have hBsa : ∀ y, IsSelfAdjoint (weightedOp F y) := isSelfAdjoint_weightedOp hF
  have hAF : ∀ x y b, weightedOp E x * F y b = F y b * weightedOp E x := by
    intro x y b
    simp only [weightedOp, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, hcomm]
  have hABc : ∀ x y, weightedOp E x * weightedOp F y = weightedOp F y * weightedOp E x :=
    fun x y => mul_weightedOp_comm (hAF x) y
  have hswap : ∀ x y (v : H), weightedOp F y (weightedOp E x v) =
      weightedOp E x (weightedOp F y v) := fun x y v =>
    (congrArg (fun R : H →L[ℂ] H => R v) (hABc x y)).symm
  have hmargE : ∀ x a, (⟪ψ, E x a ψ⟫_ℂ).re = ∑ b, pvmCorrelationTable E F ψ x 0 a b := by
    intro x a
    have : E x a ψ = ∑ b, (E x a * F 0 b) ψ := by
      calc E x a ψ = E x a ((∑ b, F 0 b) ψ) := by rw [hF.2.2 0]; rfl
        _ = ∑ b, (E x a * F 0 b) ψ := by rw [sum_apply, map_sum]; rfl
    rw [this, inner_sum, Complex.re_sum]; rfl
  have hmargF : ∀ b, (⟪ψ, F 1 b ψ⟫_ℂ).re = ∑ a, pvmCorrelationTable E F ψ 0 1 a b := by
    intro b
    have : F 1 b ψ = ∑ a, (E 0 a * F 1 b) ψ := by
      calc F 1 b ψ = (∑ a, E 0 a) (F 1 b ψ) := by rw [hE.2.2 0]; rfl
        _ = ∑ a, (E 0 a * F 1 b) ψ := by rw [sum_apply]; rfl
    rw [this, inner_sum, Complex.re_sum]; rfl
  have hAB_apply : ∀ x y, (⟪ψ, weightedOp E x (weightedOp F y ψ)⟫_ℂ).re =
      ∑ a, ∑ b, OQP34.wt a * OQP34.wt b * pvmCorrelationTable E F ψ x y a b := by
    intro x y
    simp only [weightedOp, sum_apply, smul_apply, map_sum, map_smul,
      Finset.smul_sum, inner_sum, inner_smul_right, Complex.re_sum, Complex.re_ofReal_mul,
      pvmCorrelationTable_apply, mul_apply_eq_comp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hAA : ∀ x, (⟪ψ, weightedOp E x (weightedOp E x ψ)⟫_ℂ).re =
      ∑ a, ∑ b, OQP34.wt a * OQP34.wt a * pvmCorrelationTable E F ψ x 0 a b := by
    intro x
    rw [weightedOp_apply_apply hE x ψ, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [inner_smul_right, inner_smul_right, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      hmargE, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hBB : (⟪ψ, weightedOp F 1 (weightedOp F 1 ψ)⟫_ℂ).re =
      ∑ a, ∑ b, OQP34.wt b * OQP34.wt b * pvmCorrelationTable E F ψ 0 1 a b := by
    rw [Finset.sum_comm, weightedOp_apply_apply hF 1 ψ, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [inner_smul_right, inner_smul_right, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      hmargF, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hA1 : ∀ x, (⟪ψ, weightedOp E x ψ⟫_ℂ).re =
      ∑ a, ∑ b, OQP34.wt a * pvmCorrelationTable E F ψ x 0 a b := by
    intro x
    simp only [weightedOp, sum_apply, smul_apply, inner_sum, inner_smul_right,
      Complex.re_sum, Complex.re_ofReal_mul, hmargE, Finset.mul_sum]
  have hB1 : (⟪ψ, weightedOp F 1 ψ⟫_ℂ).re =
      ∑ a, ∑ b, OQP34.wt b * pvmCorrelationTable E F ψ 0 1 a b := by
    rw [Finset.sum_comm]
    simp only [weightedOp, sum_apply, smul_apply, inner_sum, inner_smul_right,
      Complex.re_sum, Complex.re_ofReal_mul, hmargF, Finset.mul_sum]
  set T : H →L[ℂ] H := weightedOp E 0 + weightedOp E 1 + weightedOp F 1 with hTdef
  have hTsa : IsSelfAdjoint T := ((hAsa 0).add (hAsa 1)).add (hBsa 1)
  have hTψ : T ψ = weightedOp E 0 ψ + weightedOp E 1 ψ + weightedOp F 1 ψ := rfl
  -- the nine terms of `⟪T ψ, T ψ⟫`
  have t00 := hAA 0
  rw [← OQP34.inner_selfAdjoint_left (hAsa 0)] at t00
  have t11 := hAA 1
  rw [← OQP34.inner_selfAdjoint_left (hAsa 1)] at t11
  have t22 := hBB
  rw [← OQP34.inner_selfAdjoint_left (hBsa 1)] at t22
  have t01 : (⟪weightedOp E 0 ψ, weightedOp E 1 ψ⟫_ℂ).re =
      ∑ a, ∑ b, OQP34.wt a * OQP34.wt b * pvmCorrelationTable E F ψ 1 0 a b := by
    rw [h0, OQP34.inner_selfAdjoint_left (hBsa 0), hswap 1 0 ψ]
    exact hAB_apply 1 0
  have t10 : (⟪weightedOp E 1 ψ, weightedOp E 0 ψ⟫_ℂ).re =
      ∑ a, ∑ b, OQP34.wt a * OQP34.wt b * pvmCorrelationTable E F ψ 1 0 a b := by
    rw [h0, OQP34.inner_selfAdjoint_left (hAsa 1)]
    exact hAB_apply 1 0
  have t02 : (⟪weightedOp E 0 ψ, weightedOp F 1 ψ⟫_ℂ).re =
      ∑ a, ∑ b, OQP34.wt a * OQP34.wt b * pvmCorrelationTable E F ψ 0 1 a b := by
    rw [OQP34.inner_selfAdjoint_left (hAsa 0)]
    exact hAB_apply 0 1
  have t20 : (⟪weightedOp F 1 ψ, weightedOp E 0 ψ⟫_ℂ).re =
      ∑ a, ∑ b, OQP34.wt a * OQP34.wt b * pvmCorrelationTable E F ψ 0 1 a b := by
    rw [OQP34.inner_selfAdjoint_left (hBsa 1), hswap 0 1 ψ]
    exact hAB_apply 0 1
  have t12 : (⟪weightedOp E 1 ψ, weightedOp F 1 ψ⟫_ℂ).re =
      ∑ a, ∑ b, OQP34.wt a * OQP34.wt b * pvmCorrelationTable E F ψ 1 1 a b := by
    rw [OQP34.inner_selfAdjoint_left (hAsa 1)]
    exact hAB_apply 1 1
  have t21 : (⟪weightedOp F 1 ψ, weightedOp E 1 ψ⟫_ℂ).re =
      ∑ a, ∑ b, OQP34.wt a * OQP34.wt b * pvmCorrelationTable E F ψ 1 1 a b := by
    rw [OQP34.inner_selfAdjoint_left (hBsa 1), hswap 1 1 ψ]
    exact hAB_apply 1 1
  have hsplit : ∀ x y : Fin 2, (∑ a, ∑ b, OQP34.wt a * OQP34.wt b *
      (pvmCorrelationTable E F ψ 1 0 a b + pvmCorrelationTable E F ψ 0 1 a b +
        pvmCorrelationTable E F ψ 1 1 a b)) =
      (∑ a, ∑ b, OQP34.wt a * OQP34.wt b * pvmCorrelationTable E F ψ 1 0 a b) +
      (∑ a, ∑ b, OQP34.wt a * OQP34.wt b * pvmCorrelationTable E F ψ 0 1 a b) +
      (∑ a, ∑ b, OQP34.wt a * OQP34.wt b * pvmCorrelationTable E F ψ 1 1 a b) := by
    intro _ _
    simp only [mul_add, Finset.sum_add_distrib]
  have hTT : (⟪T ψ, T ψ⟫_ℂ).re =
      (∑ a, ∑ b, OQP34.wt a * OQP34.wt a * pvmCorrelationTable E F ψ 0 0 a b) +
      (∑ a, ∑ b, OQP34.wt a * OQP34.wt a * pvmCorrelationTable E F ψ 1 0 a b) +
      (∑ a, ∑ b, OQP34.wt b * OQP34.wt b * pvmCorrelationTable E F ψ 0 1 a b) +
      2 * (∑ a, ∑ b, OQP34.wt a * OQP34.wt b *
        (pvmCorrelationTable E F ψ 1 0 a b + pvmCorrelationTable E F ψ 0 1 a b +
          pvmCorrelationTable E F ψ 1 1 a b)) := by
    rw [hsplit 0 0, hTψ]
    simp only [inner_add_left, inner_add_right, Complex.add_re]
    rw [t00, t01, t02, t10, t11, t12, t20, t21, t22]
    ring
  have hT1 : (⟪ψ, T ψ⟫_ℂ).re =
      (∑ a, ∑ b, OQP34.wt a * pvmCorrelationTable E F ψ 0 0 a b) +
      (∑ a, ∑ b, OQP34.wt a * pvmCorrelationTable E F ψ 1 0 a b) +
      (∑ a, ∑ b, OQP34.wt b * pvmCorrelationTable E F ψ 0 1 a b) := by
    rw [hTψ, inner_add_right, inner_add_right, Complex.add_re, Complex.add_re, hA1 0, hA1 1,
      hB1]
  have hLψ : (T - (γ : ℂ) • (1 : H →L[ℂ] H)) ψ = T ψ - (γ : ℂ) • ψ := rfl
  have e1 : ⟪T ψ, (γ : ℂ) • ψ⟫_ℂ = (γ : ℂ) * ⟪ψ, T ψ⟫_ℂ := by
    rw [inner_smul_right, OQP34.inner_selfAdjoint_left hTsa]
  have e2 : ⟪(γ : ℂ) • ψ, T ψ⟫_ℂ = (γ : ℂ) * ⟪ψ, T ψ⟫_ℂ := by
    rw [inner_smul_left, Complex.conj_ofReal]
  have e3 : ⟪(γ : ℂ) • ψ, (γ : ℂ) • ψ⟫_ℂ = ((γ ^ 2 : ℝ) : ℂ) := by
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, hψ]
    push_cast; ring
  rw [← OQP34.re_inner_self_eq_norm_sq', hLψ, inner_sub_left, inner_sub_right, inner_sub_right,
    e1, e2, e3]
  simp only [Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re]
  rw [hTT, hT1]
  unfold witnessF23
  ring

/-- The cubic identity `A (A - 1) (A - 2) = 0` (as `OQP34.weightedOp_cubic`, any setting type). -/
theorem weightedOp_cubic {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S : Type*} {E : S → OQP34.Outcome → H →L[ℂ] H}
    (hE : IsCompletePVMSystem H E) (x : S) :
    weightedOp E x * (weightedOp E x - 1) * (weightedOp E x - 2) = 0 := by
  set A := weightedOp E x
  have hsum : ∑ a, E x a = 1 := hE.2.2 x
  have hterm : ∀ a, A * (A - 1) * (A - 2) * E x a = 0 := by
    intro a
    have h1 : A * E x a = (OQP34.wt a : ℂ) • E x a := weightedOp_mul_proj hE x a
    have h2 : (A - 2) * E x a = ((OQP34.wt a : ℂ) - 2) • E x a := by
      rw [sub_mul, h1, sub_smul, two_mul, two_smul]
    have h3 : (A - 1) * E x a = ((OQP34.wt a : ℂ) - 1) • E x a := by
      rw [sub_mul, h1, sub_smul, one_mul, one_smul]
    calc A * (A - 1) * (A - 2) * E x a
        = A * (A - 1) * ((A - 2) * E x a) := by rw [mul_assoc]
      _ = ((OQP34.wt a : ℂ) - 2) • (A * ((A - 1) * E x a)) := by
          rw [h2, mul_smul_comm, mul_assoc]
      _ = ((OQP34.wt a : ℂ) - 2) • (((OQP34.wt a : ℂ) - 1) • (A * E x a)) := by
          rw [h3, mul_smul_comm]
      _ = (((OQP34.wt a : ℂ) - 2) * ((OQP34.wt a : ℂ) - 1) * (OQP34.wt a : ℂ)) • E x a := by
          rw [h1, smul_smul, smul_smul]
      _ = 0 := by
          have : ((OQP34.wt a : ℂ) - 2) * ((OQP34.wt a : ℂ) - 1) * (OQP34.wt a : ℂ) = 0 := by
            fin_cases a <;> simp [OQP34.wt]
          rw [this, zero_smul]
  calc A * (A - 1) * (A - 2)
      = A * (A - 1) * (A - 2) * ∑ a, E x a := by rw [hsum, mul_one]
    _ = ∑ a, A * (A - 1) * (A - 2) * E x a := Finset.mul_sum _ _ _
    _ = 0 := Finset.sum_eq_zero fun a _ => hterm a

/-! ### Extraction -/

/-- Lemma E: if `γ ∈ Γ(C_qc)`, there is a γ-triple on a nonzero complex Hilbert space. -/
theorem exists_gammaTriple_of_mem_gammaSet23_cqc {γ : ℝ}
    (hγ : γ ∈ gammaSet23
      (CommutingOperatorCorrelations (Fin 2) (Fin 2) OQP34.Outcome OQP34.Outcome)) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (_ : Nontrivial K) (A : OQP34.Setting → K →L[ℂ] K), OQP34.IsGammaTriple A γ := by
  obtain ⟨p, hp, hsync, hwit⟩ := hγ
  obtain ⟨H, _, _, _, E, F, ψ, hE, hF, hcomm, hψ, rfl⟩ := hp
  have hpE : ∀ x y a b, pvmCorrelationTable E F ψ x y a b = (⟪ψ, (E x a * F y b) ψ⟫_ℂ).re :=
    fun _ _ _ _ => rfl
  -- Lemma S: synchrony at `(0, 0)` gives `E_{0,a} ψ = F_{0,a} ψ`.
  have hzero : ∀ a b, a ≠ b → (E 0 a * F 0 b) ψ = 0 := by
    intro a b hab
    have h := OQP34.norm_sq_mul_apply (hE.1 0 a) (hF.1 0 b) (hcomm 0 0 a b) ψ
    rw [← hpE, hsync a b hab] at h
    exact norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h)
  have hEF : ∀ a, E 0 a ψ = F 0 a ψ := by
    intro a
    have hl : E 0 a ψ = ∑ b, (E 0 a * F 0 b) ψ := by
      calc E 0 a ψ = E 0 a ((∑ b, F 0 b) ψ) := by rw [hF.2.2 0]; rfl
        _ = ∑ b, (E 0 a * F 0 b) ψ := by rw [sum_apply, map_sum]; rfl
    have hr : F 0 a ψ = ∑ a', (E 0 a' * F 0 a) ψ := by
      calc F 0 a ψ = (∑ a', E 0 a') (F 0 a ψ) := by rw [hE.2.2 0]; rfl
        _ = ∑ a', (E 0 a' * F 0 a) ψ := by rw [sum_apply]; rfl
    rw [hl, hr, Finset.sum_eq_single a (fun b _ hb => hzero a b (Ne.symm hb)) (by simp),
      Finset.sum_eq_single a (fun b _ hb => hzero b a hb) (by simp)]
  have h0 : weightedOp E 0 ψ = weightedOp F 0 ψ := by
    simp only [weightedOp, sum_apply, smul_apply, hEF]
  have hAsa : ∀ x, IsSelfAdjoint (weightedOp E x) := isSelfAdjoint_weightedOp hE
  have hAF : ∀ x y b, weightedOp E x * F y b = F y b * weightedOp E x := by
    intro x y b
    simp only [weightedOp, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, hcomm]
  have hAB : ∀ x y, weightedOp E x * weightedOp F y = weightedOp F y * weightedOp E x :=
    fun x y => mul_weightedOp_comm (hAF x) y
  -- Lemma V: `(A_0 + A_1 + B_1) ψ = γ ψ`.
  have hnorm := norm_sq_eq_witnessF23 hE hF hcomm hψ h0 γ
  have hLψ0 : ((weightedOp E 0 + weightedOp E 1 + weightedOp F 1) -
      (γ : ℂ) • (1 : H →L[ℂ] H)) ψ = 0 := by
    rw [hwit] at hnorm
    exact norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hnorm)
  have hsumψ : weightedOp E 0 ψ + weightedOp E 1 ψ + weightedOp F 1 ψ = (γ : ℂ) • ψ :=
    sub_eq_zero.mp hLψ0
  let Tfull : H →L[ℂ] H := (γ : ℂ) • (1 : H →L[ℂ] H) - weightedOp E 0 - weightedOp E 1
  have hTfull_apply : ∀ v, Tfull v = (γ : ℂ) • v - weightedOp E 0 v - weightedOp E 1 v :=
    fun _ => rfl
  have hTsa : IsSelfAdjoint Tfull :=
    ((IsSelfAdjoint.smul (by rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal])
      (IsStarProjection.one _).isSelfAdjoint).sub (hAsa 0)).sub (hAsa 1)
  -- `Tfull (R ψ) = R (B_1 ψ)` for every `R` commuting with `A_0` and `A_1`.
  have hkey : ∀ R : H →L[ℂ] H, weightedOp E 0 * R = R * weightedOp E 0 →
      weightedOp E 1 * R = R * weightedOp E 1 → Tfull (R ψ) = R (weightedOp F 1 ψ) := by
    intro R h0R h1R
    have e0 : weightedOp E 0 (R ψ) = R (weightedOp E 0 ψ) :=
      congrArg (fun S : H →L[ℂ] H => S ψ) h0R
    have e1 : weightedOp E 1 (R ψ) = R (weightedOp E 1 ψ) :=
      congrArg (fun S : H →L[ℂ] H => S ψ) h1R
    have hB : weightedOp F 1 ψ = (γ : ℂ) • ψ - weightedOp E 0 ψ - weightedOp E 1 ψ := by
      rw [← hsumψ]; abel
    rw [hTfull_apply, hB, map_sub, map_sub, map_smul, e0, e1]
  have two_comm : ∀ R : H →L[ℂ] H, (2 : H →L[ℂ] H) * R = R * 2 := fun R => by
    rw [two_mul, mul_two]
  have step : ∀ R : H →L[ℂ] H, weightedOp E 0 * R = R * weightedOp E 0 →
      weightedOp E 1 * R = R * weightedOp E 1 →
      (Tfull - 2) (R ψ) = (R * (weightedOp F 1 - 2)) ψ ∧
        (Tfull - 1) (R ψ) = (R * (weightedOp F 1 - 1)) ψ ∧
        Tfull (R ψ) = (R * weightedOp F 1) ψ := by
    intro R h0R h1R
    have e2 : Tfull (R ψ) - (2 : H →L[ℂ] H) (R ψ) =
        R (weightedOp F 1 ψ - (2 : H →L[ℂ] H) ψ) := by
      rw [hkey R h0R h1R, map_sub, show (2 : H →L[ℂ] H) (R ψ) = R ((2 : H →L[ℂ] H) ψ) from
        congrArg (fun S : H →L[ℂ] H => S ψ) (two_comm R)]
    have e1 : Tfull (R ψ) - R ψ = R (weightedOp F 1 ψ - ψ) := by
      rw [hkey R h0R h1R, map_sub]
    exact ⟨e2, e1, hkey R h0R h1R⟩
  -- The closed span of Bob-words.
  let D : Submodule ℂ H := Submodule.span ℂ (Set.range fun w : List (Fin 2 × OQP34.Outcome) ↦
    bobWordOp F w ψ)
  let K_sub : Submodule ℂ H := D.topologicalClosure
  let _ : CompleteSpace K_sub := D.isClosed_topologicalClosure.completeSpace_coe
  have hψ_mem : ψ ∈ K_sub :=
    D.le_topologicalClosure (Submodule.subset_span ⟨[], by simp [bobWordOp]⟩)
  have hnt : Nontrivial K_sub := ⟨⟨⟨ψ, hψ_mem⟩, 0, fun h ↦ by
    have h0' : ψ = 0 := congrArg Subtype.val h
    rw [h0', norm_zero] at hψ; norm_num at hψ⟩⟩
  have hWB : ∀ (w : List (Fin 2 × OQP34.Outcome)) (y : Fin 2),
      bobWordOp F w (weightedOp F y ψ) ∈ K_sub := by
    intro w y
    have hw : bobWordOp F w (weightedOp F y ψ) =
        ∑ b, (OQP34.wt b : ℂ) • bobWordOp F (w ++ [(y, b)]) ψ := by
      simp only [weightedOp, sum_apply, smul_apply, map_sum, map_smul,
        bobWordOp_append_singleton, mul_apply_eq_comp]
    rw [hw]
    exact K_sub.sum_mem fun b _ => K_sub.smul_mem _
      (D.le_topologicalClosure (Submodule.subset_span ⟨w ++ [(y, b)], rfl⟩))
  have hclosed : ∀ R : H →L[ℂ] H, (∀ w, R (bobWordOp F w ψ) ∈ K_sub) →
      ∀ v ∈ K_sub, R v ∈ K_sub := by
    intro R hR
    have hgen : Set.range (fun w : List (Fin 2 × OQP34.Outcome) ↦ bobWordOp F w ψ) ⊆
        (K_sub.comap R.toLinearMap : Set H) := by
      rintro _ ⟨w, rfl⟩
      change R (bobWordOp F w ψ) ∈ K_sub
      exact hR w
    exact D.topologicalClosure_minimal (Submodule.span_le.mpr hgen)
      (D.isClosed_topologicalClosure.preimage R.continuous)
  have hinv0 : ∀ v ∈ K_sub, weightedOp E 0 v ∈ K_sub := hclosed _ fun w => by
    have hw : weightedOp E 0 (bobWordOp F w ψ) = bobWordOp F w (weightedOp F 0 ψ) := by
      rw [← h0]
      exact congrArg (fun S : H →L[ℂ] H => S ψ) (commute_bobWordOp (hAF 0) w)
    rw [hw]; exact hWB w 0
  have hA1ψ : weightedOp E 1 ψ = (γ : ℂ) • ψ - weightedOp F 0 ψ - weightedOp F 1 ψ := by
    rw [← hsumψ, h0]; abel
  have hinv1 : ∀ v ∈ K_sub, weightedOp E 1 v ∈ K_sub := hclosed _ fun w => by
    have hw : weightedOp E 1 (bobWordOp F w ψ) = (γ : ℂ) • bobWordOp F w ψ -
        bobWordOp F w (weightedOp F 0 ψ) - bobWordOp F w (weightedOp F 1 ψ) := by
      have e : weightedOp E 1 (bobWordOp F w ψ) = bobWordOp F w (weightedOp E 1 ψ) :=
        congrArg (fun S : H →L[ℂ] H => S ψ) (commute_bobWordOp (hAF 1) w)
      rw [e, hA1ψ, map_sub, map_sub, map_smul]
    rw [hw]
    exact K_sub.sub_mem (K_sub.sub_mem (K_sub.smul_mem _
      (D.le_topologicalClosure (Submodule.subset_span ⟨w, rfl⟩))) (hWB w 0)) (hWB w 1)
  have hinvT : ∀ v ∈ K_sub, Tfull v ∈ K_sub := fun v hv => by
    rw [hTfull_apply]
    exact K_sub.sub_mem (K_sub.sub_mem (K_sub.smul_mem _ hv) (hinv0 v hv)) (hinv1 v hv)
  -- The cubic identity of `Tfull` on the closed span (closed kernel).
  have hc2 : ∀ x, weightedOp E x * (weightedOp F 1 - 2) =
      (weightedOp F 1 - 2) * weightedOp E x := fun x => by
    rw [mul_sub, sub_mul, hAB x 1, mul_two, two_mul]
  have hc1 : ∀ x, weightedOp E x * (weightedOp F 1 - 1) =
      (weightedOp F 1 - 1) * weightedOp E x := fun x => by
    rw [mul_sub, sub_mul, hAB x 1, mul_one, one_mul]
  have hcubT : ∀ v ∈ K_sub, (Tfull * (Tfull - 1) * (Tfull - 2)) v = 0 := by
    have hgen : Set.range (fun w : List (Fin 2 × OQP34.Outcome) ↦ bobWordOp F w ψ) ⊆
        (LinearMap.ker (Tfull * (Tfull - 1) * (Tfull - 2)).toLinearMap : Set H) := by
      rintro _ ⟨w, rfl⟩
      have hR2 : ∀ x, weightedOp E x * (bobWordOp F w * (weightedOp F 1 - 2)) =
          (bobWordOp F w * (weightedOp F 1 - 2)) * weightedOp E x := fun x =>
        comm_mul_of_comm (commute_bobWordOp (hAF x) w) (hc2 x)
      have hR3 : ∀ x, weightedOp E x *
          (bobWordOp F w * (weightedOp F 1 - 2) * (weightedOp F 1 - 1)) =
          (bobWordOp F w * (weightedOp F 1 - 2) * (weightedOp F 1 - 1)) * weightedOp E x :=
        fun x => comm_mul_of_comm (hR2 x) (hc1 x)
      have s1 := (step (bobWordOp F w) (commute_bobWordOp (hAF 0) w)
        (commute_bobWordOp (hAF 1) w)).1
      have s2 := (step _ (hR2 0) (hR2 1)).2.1
      have s3 := (step _ (hR3 0) (hR3 1)).2.2
      have hz : bobWordOp F w * (weightedOp F 1 - 2) * (weightedOp F 1 - 1) * weightedOp F 1 =
          0 := by
        rw [mul_assoc, mul_assoc, ← mul_assoc (weightedOp F 1 - 2), weightedOp_cubic_rev hF 1,
          mul_zero]
      change Tfull ((Tfull - 1) ((Tfull - 2) (bobWordOp F w ψ))) = 0
      rw [s1, s2, s3, hz, zero_apply]
    exact D.topologicalClosure_minimal (Submodule.span_le.mpr hgen)
      (isClosed_singleton.preimage (Tfull * (Tfull - 1) * (Tfull - 2)).continuous)
  -- The restrictions form a γ-triple.
  let restr : ∀ R : H →L[ℂ] H, (∀ v ∈ K_sub, R v ∈ K_sub) → K_sub →L[ℂ] K_sub := fun R hR =>
    { toFun := fun v ↦ ⟨R v.1, hR v.1 v.2⟩
      map_add' := fun u v ↦ Subtype.ext (R.map_add u.1 v.1)
      map_smul' := fun c v ↦ Subtype.ext (R.map_smul c v.1)
      cont := (R.continuous.comp continuous_subtypeVal).subtype_mk _ }
  have hr_apply : ∀ (R : H →L[ℂ] H) (hR : ∀ v ∈ K_sub, R v ∈ K_sub) (v : K_sub),
      (restr R hR v : H) = R v := fun _ _ _ => rfl
  have restr_sa : ∀ (R : H →L[ℂ] H) (hR : ∀ v ∈ K_sub, R v ∈ K_sub), IsSelfAdjoint R →
      IsSelfAdjoint (restr R hR) := by
    intro R hR hsa
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    ext1 v; apply ext_inner_left ℂ; intro u
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact OQP34.inner_selfAdjoint_left hsa u.1 v.1
  have restr_cub : ∀ (R : H →L[ℂ] H) (hR : ∀ v ∈ K_sub, R v ∈ K_sub),
      (∀ v ∈ K_sub, (R * (R - 1) * (R - 2)) v = 0) →
      restr R hR * (restr R hR - 1) * (restr R hR - 2) = 0 := by
    intro R hR hc
    ext1 v
    apply Subtype.ext
    have h := hc v.1 v.2
    simp only [mul_apply_eq_comp, sub_apply, zero_apply] at h ⊢
    simpa [hr_apply] using h
  have hcubA : ∀ x, ∀ v ∈ K_sub,
      (weightedOp E x * (weightedOp E x - 1) * (weightedOp E x - 2)) v = 0 := fun x v _ => by
    rw [weightedOp_cubic hE x, zero_apply]
  let P : OQP34.Setting → K_sub →L[ℂ] K_sub :=
    ![restr _ hinv0, restr _ hinv1, restr _ hinvT]
  refine ⟨K_sub, inferInstance, inferInstance, inferInstance, hnt, P, ?_, ?_, ?_⟩
  · intro x
    fin_cases x
    · exact restr_sa _ hinv0 (hAsa 0)
    · exact restr_sa _ hinv1 (hAsa 1)
    · exact restr_sa _ hinvT hTsa
  · intro x
    fin_cases x
    · exact restr_cub _ hinv0 (hcubA 0)
    · exact restr_cub _ hinv1 (hcubA 1)
    · exact restr_cub _ hinvT hcubT
  · ext1 v; apply Subtype.ext
    rw [Fin.sum_univ_three]
    show weightedOp E 0 v.1 + weightedOp E 1 v.1 + Tfull v.1 = (γ : ℂ) • v.1
    rw [hTfull_apply]; abel

/-- Lemma Q: `Γ(C_qc) ⊆ ℚ`. -/
theorem gammaSet23_cqc_rational {γ : ℝ}
    (hγ : γ ∈ gammaSet23
      (CommutingOperatorCorrelations (Fin 2) (Fin 2) OQP34.Outcome OQP34.Outcome)) :
    ∃ q : ℚ, γ = q := by
  obtain ⟨K, _, _, _, _, A, hA⟩ := exists_gammaTriple_of_mem_gammaSet23_cqc hγ
  exact hA.rational

end OQP34X
