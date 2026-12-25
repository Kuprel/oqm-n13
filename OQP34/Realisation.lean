/-
Copyright (c) 2026 Zayn Blore. Released under the Apache License 2.0.

Changed in the port from Lean 4.36.0 to Lean 4.38.0-rc2: the part on entrywise conjugation and the
maximally entangled state (ten declarations) is moved to `OQP34/MaxEnt.lean`, which this file now
imports. The declarations that remain are unchanged.
-/
module

public import OQP34.Ladder
public import OQP34.Extraction
public import OQP34.MaxEnt

/-!
# From a finite-dimensional γ-triple to a correlation in `C_q`

* `OQP34.FinFamilyExists.mem_gammaSet_cq`: a γ-triple on a nonzero finite-dimensional space
  gives `γ ∈ Γ(C_q)` (Lemma 7 of the written proof).
* `OQP34.ladder_mem_gammaSet_cq`: `3 - 1/m ∈ Γ(C_q)` for every `m ≥ 1`.

The space is first moved to `ℂⁿ` by an orthonormal basis. Alice measures the family `E`; Bob
measures the entrywise complex conjugates `Ē`, which are again projection-valued measures; the
state is the maximally entangled vector `Φ = n^{-1/2} Σ_i e_i ⊗ e_i`. For self-adjoint `P`,
`(1 ⊗ P̄) Φ = (P ⊗ 1) Φ`, so Alice's and Bob's weighted operators agree on `Φ`, and the witness
is `‖(Σ_x A_x - γ) Φ‖² = 0`.
-/

@[expose] public section

noncomputable section

open CStarAlgebra ContinuousLinearMap
open scoped InnerProductSpace

namespace OQP34

/-! ### Moving a family along a star-algebra isomorphism -/

section Transport

variable {K K' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']

theorem IsFamily.map (φ : (K →L[ℂ] K) ≃⋆ₐ[ℂ] (K' →L[ℂ] K'))
    {E : Setting → Outcome → K →L[ℂ] K} {a b : Setting → ℝ} {γ : ℝ} (h : IsFamily E a b γ) :
    IsFamily (fun x i => φ (E x i)) a b γ := by
  refine ⟨⟨fun x i => isStarProjection_map φ (h.pvm.1 x i), fun x i j hij => ?_, fun x => ?_⟩,
    h.pos, h.lt, ?_⟩
  · rw [← map_mul, h.pvm.2.1 x i j hij, map_zero]
  · rw [← map_sum, h.pvm.2.2 x, map_one]
  · have hx : ∀ x, famOp (fun x i => φ (E x i)) a b x = φ (famOp E a b x) := fun x => by
      simp only [famOp, map_add, map_smul]
    simp only [hx, ← map_sum, h.sum, map_smul, map_one]

end Transport

/-- A γ-family on a nonzero finite-dimensional space can be moved to `ℂⁿ`, `n ≥ 1`. -/
theorem FinFamilyExists.euclidean {a b : Setting → ℝ} {γ : ℝ} (h : FinFamilyExists a b γ) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ E : Setting → Outcome →
      EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n), IsFamily E a b γ := by
  obtain ⟨K, _, _, _, _, _, E, hE⟩ := h
  exact ⟨Module.finrank ℂ K, Module.finrank_pos, _,
    hE.map (stdOrthonormalBasis ℂ K).repr.conjStarAlgEquiv⟩

/-! ### Lemma 7 -/

/-- A γ-triple on `ℂⁿ`, `n ≥ 1`, gives `γ ∈ Γ(C_q)`. -/
theorem mem_gammaSet_cq_of_isFamily {n : ℕ} (hn : 1 ≤ n)
    {E : Setting → Outcome → EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)} {γ : ℝ}
    (h : IsFamily E (fun _ => 1) (fun _ => 2) γ) :
    γ ∈ gammaSet (FiniteTensorCorrelations Setting Setting Outcome Outcome) := by
  have hEA := isCompletePVMSystem_tensorLeftCLM (dB := n) h.pvm
  have hFB := isCompletePVMSystem_tensorRightCLM (dA := n) (isCompletePVMSystem_conjHom h.pvm)
  have hkey : ∀ y b, tensorRightCLM (dA := n) (conjHom (E y b)) (maxEnt n) =
      tensorLeftCLM (dB := n) (E y b) (maxEnt n) :=
    fun y b => tensorRight_conjHom_maxEnt (h.pvm.1 y b).isSelfAdjoint
  refine ⟨pvmCorrelationTable (fun x a => tensorLeftCLM (dB := n) (E x a))
    (fun y b => tensorRightCLM (dA := n) (conjHom (E y b))) (maxEnt n),
    ⟨n, n, hn, hn, E, fun y b => conjHom (E y b), maxEnt n, h.pvm,
      isCompletePVMSystem_conjHom h.pvm, norm_maxEnt hn, rfl⟩, ?_, ?_⟩
  · intro x a b hab
    rw [pvmCorrelationTable_apply, mul_apply_eq_comp, hkey, ← mul_apply_eq_comp,
      ← tensorLeftCLM_mul, h.pvm.2.1 x a b hab, tensorLeftCLM_zero, zero_apply, inner_zero_right,
      Complex.zero_re]
  · have hAB : ∀ x, weightedOp (fun x a => tensorLeftCLM (dB := n) (E x a)) x (maxEnt n) =
        weightedOp (fun y b => tensorRightCLM (dA := n) (conjHom (E y b))) x (maxEnt n) := by
      intro x
      simp only [weightedOp, sum_apply, smul_apply, hkey]
    rw [← norm_sq_eq_witnessF hEA hFB (norm_maxEnt hn) hAB γ]
    have hw : ∀ x, weightedOp (fun x a => tensorLeftCLM (dB := n) (E x a)) x =
        tensorLeftCLM (famOp E (fun _ => 1) (fun _ => 2) x) := by
      intro x
      simp only [weightedOp, famOp, Fin.sum_univ_three, tensorLeftCLM_add, tensorLeftCLM_smul,
        wt]
      simp
    rw [Finset.sum_congr rfl fun x _ => hw x, ← tensorLeftCLM_sum, h.sum, tensorLeftCLM_smul,
      tensorLeftCLM_one, sub_self, zero_apply, norm_zero]
    norm_num

/-- Lemma 7: a γ-triple on a nonzero finite-dimensional space gives `γ ∈ Γ(C_q)`. -/
theorem FinFamilyExists.mem_gammaSet_cq {γ : ℝ}
    (h : FinFamilyExists (fun _ => 1) (fun _ => 2) γ) :
    γ ∈ gammaSet (FiniteTensorCorrelations Setting Setting Outcome Outcome) := by
  obtain ⟨n, hn, E, hE⟩ := h.euclidean
  exact mem_gammaSet_cq_of_isFamily hn hE

/-- `3 - 1/m ∈ Γ(C_q)` for every `m ≥ 1`. -/
theorem ladder_mem_gammaSet_cq (m : ℕ) (hm : 1 ≤ m) :
    3 - 1 / (m : ℝ) ∈ gammaSet (FiniteTensorCorrelations Setting Setting Outcome Outcome) :=
  (finFamilyExists_ladder m hm).mem_gammaSet_cq

end OQP34
