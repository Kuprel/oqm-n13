/-
Released under the Apache License 2.0.

The proofs in this file are those of `OQP34.not_isSemialgebraic_multi`,
`OQP34.not_isSemialgebraic_multi_of_subset_cqa` and `OQP34.not_isSemialgebraic_multi_cqa` in
`OQP34/MoreParties.lean` (Copyright (c) 2026 Zayn Blore, Apache License 2.0), with the two-party
theorem for at least 3 settings and 3 outcomes replaced by a hypothesis.
-/
module

public import OQP34.MoreParties

/-!
# From a two-party statement to tables for `m + 2` parties

`OQP34.MoreParties` reduces a statement about tables of `m + 2` parties to a statement about
two-party tables: the map `OQP34.dropParties` keeps parties `0` and `1`, gives every other party a
fixed setting and sums over the other parties' outcomes. There the two-party statement is
`OQP34.not_isSemialgebraic_of_three_le` (at least 3 settings and 3 outcomes for each party).

Here the two-party statement is a hypothesis `hbase`: no set between the two-party `C_q` and
`C_qc`, for the alphabets of parties `0` and `1`, is semialgebraic. So the reduction can be used
for any alphabets for which the two-party statement is proved.

* `OQP34X.not_isSemialgebraic_multi_of_base`: every set between `C_q` and `C_qc`.
* `OQP34X.not_isSemialgebraic_multi_of_subset_cqa_of_base`: every set between `C_q` and `C_qa`.
* `OQP34X.not_isSemialgebraic_multi_cqa_of_base`: `C_qa` itself.

The first is stated for alphabets in any universe, as `OQP34.not_isSemialgebraic_multi` is. The
other two take the alphabets in `Type`, because `OQP34.image_dropParties_cqa_subset` does (it uses
PaperLib's `approxTensorCorrelations_subset_commutingOperatorCorrelations`, stated in `Type`).
-/

@[expose] public section

noncomputable section

open CStarAlgebra

namespace OQP34X

/-- `OQP34.not_isSemialgebraic_multi` with the two-party theorem as a hypothesis. Take `m + 2`
parties with nonempty finite sets of settings and outcomes. If no set between the two-party `C_q`
and `C_qc` for the alphabets of parties `0` and `1` is semialgebraic, then no set between the
`(m + 2)`-party `C_q` and `C_qc` is semialgebraic. -/
theorem not_isSemialgebraic_multi_of_base {m : ℕ} {X A : Fin (m + 2) → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (X i)] [∀ i, Nonempty (A i)]
    (hbase : ∀ C' : Set (BipartiteCorrelation (X 0) (X 1) (A 0) (A 1)),
      FiniteTensorCorrelations (X 0) (X 1) (A 0) (A 1) ⊆ C' →
      C' ⊆ CommutingOperatorCorrelations (X 0) (X 1) (A 0) (A 1) →
      ¬OQP34.IsSemialgebraicBehaviorSet C')
    (C : Set (OQP34.MultiCorrelation X A)) (hq : OQP34.MultiFiniteTensorCorrelations X A ⊆ C)
    (hqc : C ⊆ OQP34.MultiCommutingOperatorCorrelations X A) :
    ¬OQP34.IsSemialgebraicMultiSet C := by
  intro hC
  let z : (j : Fin m) → X j.succ.succ := fun j => Classical.arbitrary _
  exact hbase (OQP34.dropParties z '' C) (OQP34.cq_subset_image_dropParties z hq)
    (OQP34.image_dropParties_subset z hqc) (OQP34.isSemialgebraic_image_dropParties z hC)

/-- `OQP34.not_isSemialgebraic_multi_of_subset_cqa` with the two-party theorem as a hypothesis:
under `hbase`, no set between the `(m + 2)`-party `C_q` and `C_qa` is semialgebraic. The alphabets
are in `Type`, as in `OQP34.image_dropParties_cqa_subset`. -/
theorem not_isSemialgebraic_multi_of_subset_cqa_of_base {m : ℕ} {X A : Fin (m + 2) → Type}
    [∀ i, Fintype (X i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (X i)] [∀ i, Nonempty (A i)]
    (hbase : ∀ C' : Set (BipartiteCorrelation (X 0) (X 1) (A 0) (A 1)),
      FiniteTensorCorrelations (X 0) (X 1) (A 0) (A 1) ⊆ C' →
      C' ⊆ CommutingOperatorCorrelations (X 0) (X 1) (A 0) (A 1) →
      ¬OQP34.IsSemialgebraicBehaviorSet C')
    (C : Set (OQP34.MultiCorrelation X A)) (hq : OQP34.MultiFiniteTensorCorrelations X A ⊆ C)
    (hqa : C ⊆ OQP34.MultiApproxTensorCorrelations X A) :
    ¬OQP34.IsSemialgebraicMultiSet C := by
  intro hC
  let z : (j : Fin m) → X j.succ.succ := fun j => Classical.arbitrary _
  exact hbase (OQP34.dropParties z '' C) (OQP34.cq_subset_image_dropParties z hq)
    ((Set.image_mono hqa).trans (OQP34.image_dropParties_cqa_subset z))
    (OQP34.isSemialgebraic_image_dropParties z hC)

/-- `OQP34.not_isSemialgebraic_multi_cqa` with the two-party theorem as a hypothesis: under
`hbase`, the `(m + 2)`-party `C_qa` is not semialgebraic. -/
theorem not_isSemialgebraic_multi_cqa_of_base {m : ℕ} {X A : Fin (m + 2) → Type}
    [∀ i, Fintype (X i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (X i)] [∀ i, Nonempty (A i)]
    (hbase : ∀ C' : Set (BipartiteCorrelation (X 0) (X 1) (A 0) (A 1)),
      FiniteTensorCorrelations (X 0) (X 1) (A 0) (A 1) ⊆ C' →
      C' ⊆ CommutingOperatorCorrelations (X 0) (X 1) (A 0) (A 1) →
      ¬OQP34.IsSemialgebraicBehaviorSet C') :
    ¬OQP34.IsSemialgebraicMultiSet (OQP34.MultiApproxTensorCorrelations X A) :=
  not_isSemialgebraic_multi_of_subset_cqa_of_base (m := m) (X := X) (A := A) hbase
    (OQP34.MultiApproxTensorCorrelations X A) subset_closure subset_rfl

end OQP34X
