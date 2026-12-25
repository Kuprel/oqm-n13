/-
Copyright (c) 2026 Zayn Blore. Released under the Apache License 2.0.
-/
module

public import OQP34.PaperLib.QuantumCorrelations
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Entrywise conjugation and the maximally entangled state

Split out of `OQP34/Realisation.lean` (Zayn Blore's oqp34-lean) for the port to Lean 4.38.0-rc2, with
the proofs unchanged: the parts of that file that do not depend on γ-families, so that other
realisations can use them without importing the ladder. One statement is more general than in the
original: `isCompletePVMSystem_conjHom` now takes any setting and outcome types.

* `OQP34.isStarProjection_map`: star projections along a star-algebra isomorphism.
* `OQP34.conjHom`: `P ↦ P̄`, the entrywise complex conjugate of an operator on `ℂⁿ`.
* `OQP34.maxEnt`: the maximally entangled vector `Φ = n^{-1/2} Σ_i e_i ⊗ e_i`.
* `OQP34.tensorRight_conjHom_maxEnt`: `(1 ⊗ P̄) Φ = (P ⊗ 1) Φ` for self-adjoint `P`.
-/

@[expose] public section

noncomputable section

open CStarAlgebra ContinuousLinearMap
open scoped InnerProductSpace

namespace OQP34

/-! ### Star projections along a star-algebra isomorphism -/

section Transport

variable {K K' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']

theorem isStarProjection_map (φ : (K →L[ℂ] K) ≃⋆ₐ[ℂ] (K' →L[ℂ] K')) {P : K →L[ℂ] K}
    (hP : IsStarProjection P) : IsStarProjection (φ P) :=
  ⟨by change φ P * φ P = φ P; rw [← map_mul, hP.isIdempotentElem.eq],
   by change star (φ P) = φ P; rw [← map_star, hP.isSelfAdjoint.star_eq]⟩

end Transport

/-! ### Entrywise complex conjugation -/

section Conj

variable {n : ℕ}

/-- `P ↦ P̄`, the operator whose matrix is the entrywise conjugate of the matrix of `P`. -/
def conjHom : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →+*
    (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).toRingEquiv.toRingHom.comp
    ((starRingEnd ℂ).mapMatrix.comp
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm.toRingEquiv.toRingHom)

theorem conjHom_apply (P : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    conjHom P = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
      (((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm P).map (starRingEnd ℂ)) := rfl

theorem conjHom_star (P : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    conjHom (star P) = star (conjHom P) := by
  have key : ∀ M : Matrix (Fin n) (Fin n) ℂ,
      (star M).map (starRingEnd ℂ) = star (M.map (starRingEnd ℂ)) := fun M => by
    rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_map]
    intro z; rfl
  rw [conjHom_apply, conjHom_apply, map_star, key, map_star]

theorem isStarProjection_conjHom {P : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)}
    (hP : IsStarProjection P) : IsStarProjection (conjHom P) :=
  ⟨by change conjHom P * conjHom P = conjHom P; rw [← map_mul, hP.isIdempotentElem.eq],
   by change star (conjHom P) = conjHom P; rw [← conjHom_star, hP.isSelfAdjoint.star_eq]⟩

theorem isCompletePVMSystem_conjHom {X A : Type*} [Fintype A]
    {E : X → A → EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)}
    (hE : IsCompletePVMSystem (EuclideanSpace ℂ (Fin n)) E) :
    IsCompletePVMSystem (EuclideanSpace ℂ (Fin n)) (fun x a => conjHom (E x a)) :=
  ⟨fun x a => isStarProjection_conjHom (hE.1 x a),
   fun x a b h => by rw [← map_mul, hE.2.1 x a b h, map_zero],
   fun x => by rw [← map_sum, hE.2.2 x, map_one]⟩

end Conj

/-! ### The maximally entangled state -/

section MaxEnt

variable {n : ℕ}

/-- `Φ = n^{-1/2} Σ_i e_i ⊗ e_i`. -/
def maxEnt (n : ℕ) : EuclideanSpace ℂ (Fin n × Fin n) :=
  WithLp.toLp 2 fun p => if p.1 = p.2 then (((Real.sqrt n)⁻¹ : ℝ) : ℂ) else 0

theorem maxEnt_apply (p : Fin n × Fin n) :
    maxEnt n p = if p.1 = p.2 then (((Real.sqrt n)⁻¹ : ℝ) : ℂ) else 0 := rfl

theorem norm_maxEnt (hn : 1 ≤ n) : ‖maxEnt n‖ = 1 := by
  have hc : ‖(((Real.sqrt n)⁻¹ : ℝ) : ℂ)‖ ^ 2 = (n : ℝ)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg n)]
  have hn' : (n : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                               linarith
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fintype.sum_prod_type]
  simp only [maxEnt_apply, apply_ite (fun z : ℂ => ‖z‖ ^ 2), norm_zero, hc]
  simp [Finset.sum_ite_eq, hn']

/-- `(1 ⊗ P̄) Φ = (P ⊗ 1) Φ` for self-adjoint `P`. -/
theorem tensorRight_conjHom_maxEnt
    {P : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)} (hP : IsSelfAdjoint P) :
    tensorRightCLM (dA := n) (conjHom P) (maxEnt n) = tensorLeftCLM (dB := n) P (maxEnt n) := by
  obtain ⟨M, rfl⟩ : ∃ M, P = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M :=
    ⟨_, (StarAlgEquiv.apply_symm_apply _ P).symm⟩
  have hM : star M = M :=
    EquivLike.injective (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ))
      (by rw [map_star]; exact hP.star_eq)
  have hMe : ∀ i k, star (M k i) = M i k := fun i k => by
    rw [← Matrix.conjTranspose_apply, ← Matrix.star_eq_conjTranspose, hM]
  rw [conjHom_apply, StarAlgEquiv.symm_apply_apply]
  ext p
  obtain ⟨i, k⟩ := p
  rw [tensorRightCLM_apply, tensorLeftCLM_apply, Matrix.toEuclideanCLM_toLp,
    Matrix.toEuclideanCLM_toLp]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, maxEnt_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← hMe i k]
  rfl

end MaxEnt

end OQP34
