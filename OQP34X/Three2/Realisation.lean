/-
New file for the scenario with three settings and two outcomes per party. The proof follows
`OQP34/Realisation.lean` (Copyright (c) 2026 Zayn Blore, Apache License 2.0), from which
`conjHom`, `maxEnt`, `norm_maxEnt`, `isStarProjection_conjHom`, `isCompletePVMSystem_conjHom` and
`tensorRight_conjHom_maxEnt` are used (they are in `OQP34/MaxEnt.lean` in this port).
-/
module

public import OQP34.Realisation
public import OQP34X.Three2.Extraction

/-!
# From four projections on `ℂ^m` to a correlation in `C_q`

* `OQP34X.mem_gammaSet32_cq_of_four_projections`: four projections `R 0, R 1, R 2, R 3` on
  `ℂ^m`, `m ≥ 1`, with sum `γ` give `γ ∈ Γ(C_q)` (Lemma R').
* `OQP34X.discrete_mem_gammaSet32_cq`: `2 - 2 / m ∈ Γ(C_q)` for every `m ≥ 3`.

Alice measures `R 0, R 1, R 2` (outcome `1` is the projection, outcome `0` its complement); Bob
measures the entrywise complex conjugates of `R 0, R 1, R 3`; the state is the maximally entangled
vector `Φ`. For self-adjoint `P`, `(1 ⊗ P̄) Φ = (P ⊗ 1) Φ`, so the table is synchronous at the
setting pairs `(0, 0)` and `(1, 1)`, and
`(P_0 + P_1 + P_2 + Q_2 - γ) Φ = ((R 0 + R 1 + R 2 + R 3 - γ) ⊗ 1) Φ = 0`.

The projections need not be real here: Bob's measurements are the conjugates, whatever they are.
-/

@[expose] public section

noncomputable section

open CStarAlgebra ContinuousLinearMap
open scoped InnerProductSpace

namespace OQP34X

namespace Three2

/-! ### The two-outcome measurement of a projection -/

section PvmOfProj

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {X : Type*}

/-- The measurement with outcome `1 ↦ R x` and outcome `0 ↦ 1 - R x`. -/
def pvmOfProj (R : X → K →L[ℂ] K) (x : X) (a : Fin 2) : K →L[ℂ] K :=
  if a = 1 then R x else 1 - R x

theorem pvmOfProj_one (R : X → K →L[ℂ] K) (x : X) : pvmOfProj R x 1 = R x := by
  simp [pvmOfProj]

theorem pvmOfProj_zero (R : X → K →L[ℂ] K) (x : X) : pvmOfProj R x 0 = 1 - R x := by
  simp [pvmOfProj]

theorem pvmOfProj_congr {R R' : X → K →L[ℂ] K} {x x' : X} (h : R x = R' x') (a : Fin 2) :
    pvmOfProj R x a = pvmOfProj R' x' a := by
  unfold pvmOfProj
  rw [h]

theorem fin_two_eq_zero_or_one : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide

theorem fin_two_ne_cases : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  decide

theorem isCompletePVMSystem_pvmOfProj [CompleteSpace K] {R : X → K →L[ℂ] K}
    (hR : ∀ x, IsStarProjection (R x)) : IsCompletePVMSystem K (pvmOfProj R) := by
  refine ⟨fun x a => ?_, fun x a b hab => ?_, fun x => ?_⟩
  · rcases fin_two_eq_zero_or_one a with rfl | rfl
    · rw [pvmOfProj_zero]; exact (hR x).one_sub
    · rw [pvmOfProj_one]; exact hR x
  · have hRR : R x * R x = R x := (hR x).isIdempotentElem.eq
    rcases fin_two_ne_cases a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [pvmOfProj_zero, pvmOfProj_one, sub_mul, one_mul, hRR, sub_self]
    · rw [pvmOfProj_zero, pvmOfProj_one, mul_sub, mul_one, hRR, sub_self]
  · rw [Fin.sum_univ_two, pvmOfProj_zero, pvmOfProj_one, sub_add_cancel]

end PvmOfProj

/-- Lemma R' with Alice's and Bob's projections named separately: if `RB 0 = RA 0`,
`RB 1 = RA 1` and `RA 0 + RA 1 + RA 2 + RB 2 = γ`, then `γ ∈ Γ(C_q)`. -/
theorem mem_gammaSet32_cq_of_projections {m : ℕ} (hm : 1 ≤ m)
    {RA RB : Fin 3 → EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)}
    (hRA : ∀ x, IsStarProjection (RA x)) (hRB : ∀ y, IsStarProjection (RB y))
    (h00 : RB 0 = RA 0) (h11 : RB 1 = RA 1) {γ : ℝ}
    (hsum : RA 0 + RA 1 + RA 2 + RB 2 =
      (γ : ℂ) • (1 : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))) :
    γ ∈ gammaSet32 (FiniteTensorCorrelations (Fin 3) (Fin 3) (Fin 2) (Fin 2)) := by
  have hE := isCompletePVMSystem_pvmOfProj hRA
  have hFpre := isCompletePVMSystem_pvmOfProj hRB
  have hF := OQP34.isCompletePVMSystem_conjHom hFpre
  have hEA := isCompletePVMSystem_tensorLeftCLM (dB := m) hE
  have hFB := isCompletePVMSystem_tensorRightCLM (dA := m) hF
  have hkey : ∀ y b, tensorRightCLM (dA := m) (OQP34.conjHom (pvmOfProj RB y b))
      (OQP34.maxEnt m) = tensorLeftCLM (dB := m) (pvmOfProj RB y b) (OQP34.maxEnt m) :=
    fun y b => OQP34.tensorRight_conjHom_maxEnt (hFpre.1 y b).isSelfAdjoint
  have hB0 : ∀ b, pvmOfProj RB 0 b = pvmOfProj RA 0 b := pvmOfProj_congr h00
  have hB1 : ∀ b, pvmOfProj RB 1 b = pvmOfProj RA 1 b := pvmOfProj_congr h11
  refine ⟨pvmCorrelationTable (fun x a => tensorLeftCLM (dB := m) (pvmOfProj RA x a))
    (fun y b => tensorRightCLM (dA := m) (OQP34.conjHom (pvmOfProj RB y b))) (OQP34.maxEnt m),
    ⟨m, m, hm, hm, pvmOfProj RA, fun y b => OQP34.conjHom (pvmOfProj RB y b), OQP34.maxEnt m,
      hE, hF, OQP34.norm_maxEnt hm, rfl⟩, ⟨?_, ?_⟩, ?_⟩
  · -- synchrony at `(0, 0)`
    intro a b hab
    rw [pvmCorrelationTable_apply, mul_apply_eq_comp, hkey, hB0 b, ← mul_apply_eq_comp,
      ← tensorLeftCLM_mul, hE.2.1 0 a b hab, tensorLeftCLM_zero, zero_apply, inner_zero_right,
      Complex.zero_re]
  · -- synchrony at `(1, 1)`
    intro a b hab
    rw [pvmCorrelationTable_apply, mul_apply_eq_comp, hkey, hB1 b, ← mul_apply_eq_comp,
      ← tensorLeftCLM_mul, hE.2.1 1 a b hab, tensorLeftCLM_zero, zero_apply, inner_zero_right,
      Complex.zero_re]
  · -- the witness vanishes
    have h0 : tensorLeftCLM (dB := m) (pvmOfProj RA 0 1) (OQP34.maxEnt m) =
        tensorRightCLM (dA := m) (OQP34.conjHom (pvmOfProj RB 0 1)) (OQP34.maxEnt m) := by
      rw [hkey 0 1, hB0 1]
    have h1 : tensorLeftCLM (dB := m) (pvmOfProj RA 1 1) (OQP34.maxEnt m) =
        tensorRightCLM (dA := m) (OQP34.conjHom (pvmOfProj RB 1 1)) (OQP34.maxEnt m) := by
      rw [hkey 1 1, hB1 1]
    have hnorm := norm_sq_eq_witnessF32 hEA hFB
      (fun x y a b => tensorLeftCLM_mul_tensorRightCLM (pvmOfProj RA x a)
        (OQP34.conjHom (pvmOfProj RB y b)))
      (OQP34.norm_maxEnt hm) h0 h1 γ
    -- the sum of the four projections, in terms of the measurement operators
    have hsum' : pvmOfProj RA 0 1 + pvmOfProj RA 1 1 + pvmOfProj RA 2 1 + pvmOfProj RB 2 1 =
        (γ : ℂ) • (1 : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)) := by
      rw [pvmOfProj_one, pvmOfProj_one, pvmOfProj_one, pvmOfProj_one]
      exact hsum
    have hs : tensorLeftCLM (dB := m) (pvmOfProj RA 0 1) (OQP34.maxEnt m) +
        tensorLeftCLM (dB := m) (pvmOfProj RA 1 1) (OQP34.maxEnt m) +
        tensorLeftCLM (dB := m) (pvmOfProj RA 2 1) (OQP34.maxEnt m) +
        tensorLeftCLM (dB := m) (pvmOfProj RB 2 1) (OQP34.maxEnt m) =
        (γ : ℂ) • OQP34.maxEnt m := by
      calc tensorLeftCLM (dB := m) (pvmOfProj RA 0 1) (OQP34.maxEnt m) +
            tensorLeftCLM (dB := m) (pvmOfProj RA 1 1) (OQP34.maxEnt m) +
            tensorLeftCLM (dB := m) (pvmOfProj RA 2 1) (OQP34.maxEnt m) +
            tensorLeftCLM (dB := m) (pvmOfProj RB 2 1) (OQP34.maxEnt m)
          = (tensorLeftCLM (dB := m) (pvmOfProj RA 0 1) +
              tensorLeftCLM (dB := m) (pvmOfProj RA 1 1) +
              tensorLeftCLM (dB := m) (pvmOfProj RA 2 1) +
              tensorLeftCLM (dB := m) (pvmOfProj RB 2 1)) (OQP34.maxEnt m) := by
            rfl
        _ = tensorLeftCLM (dB := m) (pvmOfProj RA 0 1 + pvmOfProj RA 1 1 + pvmOfProj RA 2 1 +
              pvmOfProj RB 2 1) (OQP34.maxEnt m) := by
            rw [tensorLeftCLM_add, tensorLeftCLM_add, tensorLeftCLM_add]
        _ = ((γ : ℂ) • (1 : EuclideanSpace ℂ (Fin m × Fin m) →L[ℂ]
              EuclideanSpace ℂ (Fin m × Fin m))) (OQP34.maxEnt m) := by
            rw [hsum', tensorLeftCLM_smul, tensorLeftCLM_one]
        _ = (γ : ℂ) • OQP34.maxEnt m := by
            rfl
    have hvec : ((tensorLeftCLM (dB := m) (pvmOfProj RA 0 1) +
        tensorLeftCLM (dB := m) (pvmOfProj RA 1 1) +
        tensorLeftCLM (dB := m) (pvmOfProj RA 2 1) +
        tensorRightCLM (dA := m) (OQP34.conjHom (pvmOfProj RB 2 1))) -
        (γ : ℂ) • (1 : EuclideanSpace ℂ (Fin m × Fin m) →L[ℂ]
          EuclideanSpace ℂ (Fin m × Fin m))) (OQP34.maxEnt m) = 0 := by
      calc ((tensorLeftCLM (dB := m) (pvmOfProj RA 0 1) +
            tensorLeftCLM (dB := m) (pvmOfProj RA 1 1) +
            tensorLeftCLM (dB := m) (pvmOfProj RA 2 1) +
            tensorRightCLM (dA := m) (OQP34.conjHom (pvmOfProj RB 2 1))) -
            (γ : ℂ) • (1 : EuclideanSpace ℂ (Fin m × Fin m) →L[ℂ]
              EuclideanSpace ℂ (Fin m × Fin m))) (OQP34.maxEnt m)
          = tensorLeftCLM (dB := m) (pvmOfProj RA 0 1) (OQP34.maxEnt m) +
              tensorLeftCLM (dB := m) (pvmOfProj RA 1 1) (OQP34.maxEnt m) +
              tensorLeftCLM (dB := m) (pvmOfProj RA 2 1) (OQP34.maxEnt m) +
              tensorRightCLM (dA := m) (OQP34.conjHom (pvmOfProj RB 2 1)) (OQP34.maxEnt m) -
              (γ : ℂ) • OQP34.maxEnt m := by
            rfl
        _ = tensorLeftCLM (dB := m) (pvmOfProj RA 0 1) (OQP34.maxEnt m) +
              tensorLeftCLM (dB := m) (pvmOfProj RA 1 1) (OQP34.maxEnt m) +
              tensorLeftCLM (dB := m) (pvmOfProj RA 2 1) (OQP34.maxEnt m) +
              tensorLeftCLM (dB := m) (pvmOfProj RB 2 1) (OQP34.maxEnt m) -
              (γ : ℂ) • OQP34.maxEnt m := by rw [hkey 2 1]
        _ = 0 := sub_eq_zero.mpr hs
    have hzero : ‖((tensorLeftCLM (dB := m) (pvmOfProj RA 0 1) +
        tensorLeftCLM (dB := m) (pvmOfProj RA 1 1) +
        tensorLeftCLM (dB := m) (pvmOfProj RA 2 1) +
        tensorRightCLM (dA := m) (OQP34.conjHom (pvmOfProj RB 2 1))) -
        (γ : ℂ) • (1 : EuclideanSpace ℂ (Fin m × Fin m) →L[ℂ]
          EuclideanSpace ℂ (Fin m × Fin m))) (OQP34.maxEnt m)‖ ^ 2 = 0 := by
      rw [hvec, norm_zero]
      norm_num
    exact hnorm.symm.trans hzero

end Three2

/-- Lemma R': four projections on `ℂ^m`, `m ≥ 1`, with sum `γ` give `γ ∈ Γ(C_q)`. -/
theorem mem_gammaSet32_cq_of_four_projections {m : ℕ} (hm : 1 ≤ m)
    {R : Fin 4 → EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)}
    (hR : ∀ i, IsStarProjection (R i)) {γ : ℝ}
    (hsum : ∑ i : Fin 4, R i =
      (γ : ℂ) • (1 : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))) :
    γ ∈ gammaSet32 (FiniteTensorCorrelations (Fin 3) (Fin 3) (Fin 2) (Fin 2)) := by
  rw [Fin.sum_univ_four] at hsum
  have hRA : ∀ x : Fin 3, IsStarProjection ((![R 0, R 1, R 2] : Fin 3 → _) x) := by
    intro x
    fin_cases x
    · exact hR 0
    · exact hR 1
    · exact hR 2
  have hRB : ∀ y : Fin 3, IsStarProjection ((![R 0, R 1, R 3] : Fin 3 → _) y) := by
    intro y
    fin_cases y
    · exact hR 0
    · exact hR 1
    · exact hR 3
  exact Three2.mem_gammaSet32_cq_of_projections hm hRA hRB rfl rfl hsum

/-- `2 - 2 / m ∈ Γ(C_q)` for every `m ≥ 3`. -/
theorem discrete_mem_gammaSet32_cq (m : ℕ) (hm : 3 ≤ m) :
    2 - 2 / (m : ℝ) ∈ gammaSet32 (FiniteTensorCorrelations (Fin 3) (Fin 3) (Fin 2) (Fin 2)) := by
  obtain ⟨R, hR, hsum, -⟩ := exists_four_real_projections m hm
  exact mem_gammaSet32_cq_of_four_projections (by omega) hR hsum

end OQP34X
