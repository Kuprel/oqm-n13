/-
Adapted from `OQP34/TheoremA.lean` of Zayn Blore's oqp34-lean
(Copyright (c) 2026 Zayn Blore, released under the Apache License 2.0).

What is new: the scenario has two settings and three outcomes per party, and the proof uses the
γ-set `OQP34X.gammaSet23` (synchrony at one setting pair, Bob's second measurement as the third
arm of the operator relation).
-/
module

public import OQP34X.Two3.Realisation
public import OQP34.PaperLib.ApproxSubsetCommuting

/-!
# Two settings, three outcomes: no set between `C_q` and `C_qc` is semialgebraic

Theorem A of `PROOF.md`.
-/

@[expose] public section

namespace OQP34X

open CStarAlgebra

/-- For two parties with 2 settings and 3 outcomes each, no set `C` with `C_q ⊆ C ⊆ C_qc` is
semialgebraic. -/
theorem not_isSemialgebraic_two_three
    (C : Set (BipartiteCorrelation (Fin 2) (Fin 2) (Fin 3) (Fin 3)))
    (hq : FiniteTensorCorrelations (Fin 2) (Fin 2) (Fin 3) (Fin 3) ⊆ C)
    (hqc : C ⊆ CommutingOperatorCorrelations (Fin 2) (Fin 2) (Fin 3) (Fin 3)) :
    ¬OQP34.IsSemialgebraicBehaviorSet C := by
  intro hC
  have hfin : (gammaSet23 C).Finite :=
    gammaSet23_finite hC fun γ hγ => gammaSet23_cqc_rational (gammaSet23_mono hqc hγ)
  have hinj : Function.Injective fun m : ℕ => 3 - 1 / ((m + 1 : ℕ) : ℝ) := by
    intro m m' h
    simp only [sub_right_inj, one_div, inv_inj, Nat.cast_inj] at h
    omega
  exact Set.infinite_of_injective_forall_mem hinj
    (fun m => gammaSet23_mono hq (ladder_mem_gammaSet23_cq (m + 1) (by omega))) hfin

/-- `C_q` with 2 settings and 3 outcomes is not semialgebraic. -/
theorem not_isSemialgebraic_cq_two_three :
    ¬OQP34.IsSemialgebraicBehaviorSet (FiniteTensorCorrelations (Fin 2) (Fin 2) (Fin 3) (Fin 3)) :=
  not_isSemialgebraic_two_three _ subset_rfl
    (finiteTensorCorrelations_subset_commutingOperatorCorrelations _ _ _ _)

/-- `C_qc` with 2 settings and 3 outcomes is not semialgebraic. -/
theorem not_isSemialgebraic_cqc_two_three :
    ¬OQP34.IsSemialgebraicBehaviorSet
      (CommutingOperatorCorrelations (Fin 2) (Fin 2) (Fin 3) (Fin 3)) :=
  not_isSemialgebraic_two_three _
    (finiteTensorCorrelations_subset_commutingOperatorCorrelations _ _ _ _) subset_rfl

/-- `C_qa`, the closure of `C_q`, with 2 settings and 3 outcomes is not semialgebraic. -/
theorem not_isSemialgebraic_cqa_two_three :
    ¬OQP34.IsSemialgebraicBehaviorSet (ApproxTensorCorrelations (Fin 2) (Fin 2) (Fin 3) (Fin 3)) :=
  not_isSemialgebraic_two_three _ subset_closure
    (approxTensorCorrelations_subset_commutingOperatorCorrelations _ _ _ _)

end OQP34X
