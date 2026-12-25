/-
Adapted from `OQP34/Realisation.lean` of Zayn Blore's oqp34-lean
(Copyright (c) 2026 Zayn Blore, released under the Apache License 2.0).

What is new: the table is the restriction of Blore's table to Alice's settings `{0, 1}` and
Bob's settings `{0, 2}`: Alice measures `E 0`, `E 1`, Bob measures the conjugates of `E 0`,
`E 2`; synchrony is checked at the pair `(0, 0)` only, and the witness is the one of
`OQP34X.witnessF23`.
-/
module

public import OQP34.Realisation
public import OQP34X.Two3.Extraction

/-!
# Two settings, three outcomes: from a finite-dimensional γ-triple to a correlation in `C_q`

`OQP34X.mem_gammaSet23_cq_of_isFamily` and `OQP34X.ladder_mem_gammaSet23_cq`
(Lemma R of `PROOF.md`).
-/

@[expose] public section

noncomputable section

open CStarAlgebra ContinuousLinearMap
open scoped InnerProductSpace

namespace OQP34X

/-- A γ-triple on `ℂⁿ`, `n ≥ 1`, gives `γ ∈ Γ(C_q)`. -/
theorem mem_gammaSet23_cq_of_isFamily {n : ℕ} (hn : 1 ≤ n)
    {E : OQP34.Setting → OQP34.Outcome →
      EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)} {γ : ℝ}
    (h : OQP34.IsFamily E (fun _ => 1) (fun _ => 2) γ) :
    γ ∈ gammaSet23 (FiniteTensorCorrelations (Fin 2) (Fin 2) OQP34.Outcome OQP34.Outcome) := by
  have hpA : IsCompletePVMSystem (EuclideanSpace ℂ (Fin n))
      (fun (x : Fin 2) (a : OQP34.Outcome) => E (![0, 1] x) a) :=
    ⟨fun x a => h.pvm.1 _ a, fun x a b hab => h.pvm.2.1 _ a b hab, fun x => h.pvm.2.2 _⟩
  have hpB : IsCompletePVMSystem (EuclideanSpace ℂ (Fin n))
      (fun (y : Fin 2) (b : OQP34.Outcome) => OQP34.conjHom (E (![0, 2] y) b)) :=
    ⟨fun y b => OQP34.isStarProjection_conjHom (h.pvm.1 _ b),
     fun y a b hab => by rw [← map_mul, h.pvm.2.1 _ a b hab, map_zero],
     fun y => by rw [← map_sum, h.pvm.2.2 _, map_one]⟩
  have hEA : IsCompletePVMSystem (EuclideanSpace ℂ (Fin n × Fin n))
      (fun (x : Fin 2) (a : OQP34.Outcome) => tensorLeftCLM (dB := n) (E (![0, 1] x) a)) :=
    isCompletePVMSystem_tensorLeftCLM (dB := n) hpA
  have hFB : IsCompletePVMSystem (EuclideanSpace ℂ (Fin n × Fin n))
      (fun (y : Fin 2) (b : OQP34.Outcome) =>
        tensorRightCLM (dA := n) (OQP34.conjHom (E (![0, 2] y) b))) :=
    isCompletePVMSystem_tensorRightCLM (dA := n) hpB
  have hcomm : ∀ (x y : Fin 2) (a b : OQP34.Outcome),
      tensorLeftCLM (dB := n) (E (![0, 1] x) a) *
          tensorRightCLM (dA := n) (OQP34.conjHom (E (![0, 2] y) b)) =
        tensorRightCLM (dA := n) (OQP34.conjHom (E (![0, 2] y) b)) *
          tensorLeftCLM (dB := n) (E (![0, 1] x) a) :=
    fun x y a b => tensorLeftCLM_mul_tensorRightCLM _ _
  have hk0 : ∀ b, tensorRightCLM (dA := n) (OQP34.conjHom (E (![0, 2] 0) b)) (OQP34.maxEnt n) =
      tensorLeftCLM (dB := n) (E (![0, 1] 0) b) (OQP34.maxEnt n) :=
    fun b => OQP34.tensorRight_conjHom_maxEnt (h.pvm.1 0 b).isSelfAdjoint
  have hk1 : ∀ b, tensorRightCLM (dA := n) (OQP34.conjHom (E (![0, 2] 1) b)) (OQP34.maxEnt n) =
      tensorLeftCLM (dB := n) (E 2 b) (OQP34.maxEnt n) :=
    fun b => OQP34.tensorRight_conjHom_maxEnt (h.pvm.1 2 b).isSelfAdjoint
  refine ⟨pvmCorrelationTable
      (fun (x : Fin 2) (a : OQP34.Outcome) => tensorLeftCLM (dB := n) (E (![0, 1] x) a))
      (fun (y : Fin 2) (b : OQP34.Outcome) =>
        tensorRightCLM (dA := n) (OQP34.conjHom (E (![0, 2] y) b))) (OQP34.maxEnt n),
    ⟨n, n, hn, hn, fun (x : Fin 2) (a : OQP34.Outcome) => E (![0, 1] x) a,
      fun (y : Fin 2) (b : OQP34.Outcome) => OQP34.conjHom (E (![0, 2] y) b), OQP34.maxEnt n,
      hpA, hpB, OQP34.norm_maxEnt hn, rfl⟩, ?_, ?_⟩
  · intro a b hab
    rw [pvmCorrelationTable_apply, mul_apply_eq_comp, hk0, ← mul_apply_eq_comp,
      ← tensorLeftCLM_mul, h.pvm.2.1 _ a b hab, tensorLeftCLM_zero, zero_apply,
      inner_zero_right, Complex.zero_re]
  · have h0 : weightedOp (fun (x : Fin 2) (a : OQP34.Outcome) =>
          tensorLeftCLM (dB := n) (E (![0, 1] x) a)) 0 (OQP34.maxEnt n) =
        weightedOp (fun (y : Fin 2) (b : OQP34.Outcome) =>
          tensorRightCLM (dA := n) (OQP34.conjHom (E (![0, 2] y) b))) 0 (OQP34.maxEnt n) := by
      simp only [weightedOp, sum_apply, smul_apply, hk0]
    rw [← norm_sq_eq_witnessF23 hEA hFB hcomm (OQP34.norm_maxEnt hn) h0 γ]
    have hw : ∀ x, OQP34.weightedOp (fun x a => tensorLeftCLM (dB := n) (E x a)) x =
        tensorLeftCLM (OQP34.famOp E (fun _ => 1) (fun _ => 2) x) := by
      intro x
      simp only [OQP34.weightedOp, OQP34.famOp, Fin.sum_univ_three, tensorLeftCLM_add,
        tensorLeftCLM_smul, OQP34.wt]
      simp
    have hsumG : OQP34.weightedOp (fun x a => tensorLeftCLM (dB := n) (E x a)) 0 +
        OQP34.weightedOp (fun x a => tensorLeftCLM (dB := n) (E x a)) 1 +
        OQP34.weightedOp (fun x a => tensorLeftCLM (dB := n) (E x a)) 2 =
        (γ : ℂ) • (1 : EuclideanSpace ℂ (Fin n × Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n × Fin n)) := by
      have hs := h.sum
      rw [Fin.sum_univ_three] at hs
      rw [hw 0, hw 1, hw 2, ← tensorLeftCLM_add, ← tensorLeftCLM_add, hs, tensorLeftCLM_smul,
        tensorLeftCLM_one]
    have hF1 : weightedOp (fun (y : Fin 2) (b : OQP34.Outcome) =>
          tensorRightCLM (dA := n) (OQP34.conjHom (E (![0, 2] y) b))) 1 (OQP34.maxEnt n) =
        OQP34.weightedOp (fun x a => tensorLeftCLM (dB := n) (E x a)) 2 (OQP34.maxEnt n) := by
      simp only [weightedOp, OQP34.weightedOp, sum_apply, smul_apply, hk1]
    have hv : (weightedOp (fun (x : Fin 2) (a : OQP34.Outcome) =>
          tensorLeftCLM (dB := n) (E (![0, 1] x) a)) 0 +
        weightedOp (fun (x : Fin 2) (a : OQP34.Outcome) =>
          tensorLeftCLM (dB := n) (E (![0, 1] x) a)) 1 +
        weightedOp (fun (y : Fin 2) (b : OQP34.Outcome) =>
          tensorRightCLM (dA := n) (OQP34.conjHom (E (![0, 2] y) b))) 1) (OQP34.maxEnt n) =
        (γ : ℂ) • OQP34.maxEnt n := by
      have hG := congrArg (fun R : EuclideanSpace ℂ (Fin n × Fin n) →L[ℂ]
        EuclideanSpace ℂ (Fin n × Fin n) => R (OQP34.maxEnt n)) hsumG
      rw [add_apply, hF1]
      exact hG
    have hz : ((weightedOp (fun (x : Fin 2) (a : OQP34.Outcome) =>
          tensorLeftCLM (dB := n) (E (![0, 1] x) a)) 0 +
        weightedOp (fun (x : Fin 2) (a : OQP34.Outcome) =>
          tensorLeftCLM (dB := n) (E (![0, 1] x) a)) 1 +
        weightedOp (fun (y : Fin 2) (b : OQP34.Outcome) =>
          tensorRightCLM (dA := n) (OQP34.conjHom (E (![0, 2] y) b))) 1) -
        (γ : ℂ) • (1 : EuclideanSpace ℂ (Fin n × Fin n) →L[ℂ]
          EuclideanSpace ℂ (Fin n × Fin n))) (OQP34.maxEnt n) = 0 :=
      sub_eq_zero.mpr hv
    rw [hz, norm_zero]
    norm_num

/-- `3 - 1/m ∈ Γ(C_q)` for every `m ≥ 1`. -/
theorem ladder_mem_gammaSet23_cq (m : ℕ) (hm : 1 ≤ m) :
    3 - 1 / (m : ℝ) ∈
      gammaSet23 (FiniteTensorCorrelations (Fin 2) (Fin 2) OQP34.Outcome OQP34.Outcome) := by
  obtain ⟨n, hn, E, hE⟩ := (OQP34.finFamilyExists_ladder m hm).euclidean
  exact mem_gammaSet23_cq_of_isFamily hn hE

end OQP34X
