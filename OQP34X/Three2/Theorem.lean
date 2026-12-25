/-
New file. The structure of the proof follows `OQP34/TheoremA.lean` (Copyright (c) 2026 Zayn
Blore, Apache License 2.0).
-/
module

public import OQP34X.Three2.Extraction
public import OQP34X.Three2.Realisation
public import OQP34.PaperLib.ApproxSubsetCommuting

/-!
# Three settings and two outcomes: no set between `C_q` and `C_qc` is semialgebraic

For two parties with three settings and two outcomes each, every set `C` of correlations with
`C_q ⊆ C ⊆ C_qc` fails to be semialgebraic. In particular `C_q`, `C_qc` and the closure `C_qa` of
`C_q` are not semialgebraic.

Proof. If `C` were semialgebraic, `Γ(C)` would be a finite union of points and open intervals
(`OQP34X.isFiniteUnionOfPointsAndIntervals_gammaSet32`). `Γ(C) ⊆ Γ(C_qc) ⊆ ℚ`
(`OQP34X.gammaSet32_cqc_rational`), so `Γ(C)` is finite. But `Γ(C) ⊇ Γ(C_q) ∋ 2 - 2 / m` for
every `m ≥ 3` (`OQP34X.discrete_mem_gammaSet32_cq`).
-/

@[expose] public section

namespace OQP34X

open CStarAlgebra

/-- For two parties with 3 settings and 2 outcomes each, no set `C` with `C_q ⊆ C ⊆ C_qc` is
semialgebraic. -/
theorem not_isSemialgebraic_three_two
    (C : Set (BipartiteCorrelation (Fin 3) (Fin 3) (Fin 2) (Fin 2)))
    (hq : FiniteTensorCorrelations (Fin 3) (Fin 3) (Fin 2) (Fin 2) ⊆ C)
    (hqc : C ⊆ CommutingOperatorCorrelations (Fin 3) (Fin 3) (Fin 2) (Fin 2)) :
    ¬OQP34.IsSemialgebraicBehaviorSet C := by
  intro hC
  have hfin : (gammaSet32 C).Finite :=
    gammaSet32_finite hC fun γ hγ => gammaSet32_cqc_rational (gammaSet32_mono hqc hγ)
  have hinj : Function.Injective fun m : ℕ => 2 - 2 / ((m + 3 : ℕ) : ℝ) := by
    intro m m' h
    have h2 : (2 : ℝ) - 2 / ((m + 3 : ℕ) : ℝ) = 2 - 2 / ((m' + 3 : ℕ) : ℝ) := h
    have h' : (2 : ℝ) / ((m + 3 : ℕ) : ℝ) = 2 / ((m' + 3 : ℕ) : ℝ) := by linarith
    have hm : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := by positivity
    have hm' : (0 : ℝ) < ((m' + 3 : ℕ) : ℝ) := by positivity
    rw [div_eq_div_iff hm.ne' hm'.ne'] at h'
    have h3 : ((m' + 3 : ℕ) : ℝ) = ((m + 3 : ℕ) : ℝ) := by linarith
    have h4 : m' + 3 = m + 3 := by exact_mod_cast h3
    omega
  exact Set.infinite_of_injective_forall_mem hinj
    (fun m => gammaSet32_mono hq (discrete_mem_gammaSet32_cq (m + 3) (by omega))) hfin

/-- `C_q` with 3 settings and 2 outcomes is not semialgebraic. -/
theorem not_isSemialgebraic_cq_three_two :
    ¬OQP34.IsSemialgebraicBehaviorSet
      (FiniteTensorCorrelations (Fin 3) (Fin 3) (Fin 2) (Fin 2)) :=
  not_isSemialgebraic_three_two _ subset_rfl
    (finiteTensorCorrelations_subset_commutingOperatorCorrelations _ _ _ _)

/-- `C_qc` with 3 settings and 2 outcomes is not semialgebraic. -/
theorem not_isSemialgebraic_cqc_three_two :
    ¬OQP34.IsSemialgebraicBehaviorSet
      (CommutingOperatorCorrelations (Fin 3) (Fin 3) (Fin 2) (Fin 2)) :=
  not_isSemialgebraic_three_two _
    (finiteTensorCorrelations_subset_commutingOperatorCorrelations _ _ _ _) subset_rfl

/-- `C_qa`, the closure of `C_q`, with 3 settings and 2 outcomes is not semialgebraic. It lies
between `C_q` and `C_qc` by PaperLib's
`approxTensorCorrelations_subset_commutingOperatorCorrelations`. -/
theorem not_isSemialgebraic_cqa_three_two :
    ¬OQP34.IsSemialgebraicBehaviorSet
      (ApproxTensorCorrelations (Fin 3) (Fin 3) (Fin 2) (Fin 2)) :=
  not_isSemialgebraic_three_two _ subset_closure
    (approxTensorCorrelations_subset_commutingOperatorCorrelations _ _ _ _)

end OQP34X
