/-
Released under the Apache License 2.0; see the file LICENSE. The form of `isSemialgebraicTables_iff`
and of the proofs follows `Solution.lean` of Zayn Blore's repository zblore/oqp34-lean
(Copyright (c) 2026 Zayn Blore, Apache License 2.0).
-/
module

public import OQP34X.Statement
public import OQP34X.General

/-!
# Solution: quantum correlations with 3 settings and 2 outcomes, or 2 settings and 3 outcomes

The nine statements of `Challenge.lean`, with proofs. The definitions they use are in
`OQP34X/Statement.lean`; Comparator checks that the statements and the definitions agree with
`Challenge.lean`.

The first four proofs apply the reduction of `OQP34X/Bridge.lean` with two parties (`m = 0`) to a
two-party theorem: `OQP34X.not_isSemialgebraic_three_two` (`OQP34X/Three2/Theorem.lean`) or
`OQP34X.not_isSemialgebraic_two_three` (`OQP34X/Two3/Theorem.lean`). The next four are theorems of
`OQP34X/General.lean`, which passes from these two-party theorems to larger alphabets and more
parties. The last one is a case of the fifth. The written proof is in `PROOF.md`.
-/

public section

namespace OpenQuantumProblem34

/-- The sets of tables called semialgebraic in the statements are the ones called so in the library.
The library uses `TauCeti.IsSemialgebraic`, which is defined in the same way as `IsSemialgebraic`.
The sets `Cq`, `Cqa` and `Cqc` agree with the library's by definition. -/
theorem isSemialgebraicTables_iff {n : ℕ} {X A : Fin n → Type*} {C : Set (Table X A)} :
    IsSemialgebraicTables C ↔ OQP34.IsSemialgebraicMultiSet C :=
  TauCeti.isSemialgebraic_def.symm

/-- For two parties with 3 settings and 2 outcomes each, no set of tables between $\mathcal C_q$
and $\mathcal C_{qc}$ is semialgebraic. -/
theorem oqp_34.variants.three_settings_two_outcomes_between
    (C : Set (Table (fun _ : Fin 2 => Fin 3) (fun _ : Fin 2 => Fin 2)))
    (hq : Cq _ _ ⊆ C) (hqc : C ⊆ Cqc _ _) : ¬ IsSemialgebraicTables C := by
  refine isSemialgebraicTables_iff.not.2 ?_
  refine OQP34X.not_isSemialgebraic_multi_of_base (m := 0)
    (X := fun _ : Fin 2 => Fin 3) (A := fun _ : Fin 2 => Fin 2) ?_ C hq hqc
  intro C' h h'
  exact OQP34X.not_isSemialgebraic_three_two C' h h'

/-- Is $\mathcal C_{qa}$ semialgebraic for two parties with 3 settings and 2 outcomes each? No.
formal-conjectures states the question as this statement without the negation. -/
theorem oqp_34.variants.three_settings_two_outcomes :
    ¬ IsSemialgebraicTables (Cqa (fun _ : Fin 2 => Fin 3) (fun _ : Fin 2 => Fin 2)) := by
  refine isSemialgebraicTables_iff.not.2 ?_
  refine OQP34X.not_isSemialgebraic_multi_cqa_of_base (m := 0)
    (X := fun _ : Fin 2 => Fin 3) (A := fun _ : Fin 2 => Fin 2) ?_
  intro C' h h'
  exact OQP34X.not_isSemialgebraic_three_two C' h h'

/-- For two parties with 2 settings and 3 outcomes each, no set of tables between $\mathcal C_q$
and $\mathcal C_{qc}$ is semialgebraic. -/
theorem oqp_34.variants.two_settings_three_outcomes_between
    (C : Set (Table (fun _ : Fin 2 => Fin 2) (fun _ : Fin 2 => Fin 3)))
    (hq : Cq _ _ ⊆ C) (hqc : C ⊆ Cqc _ _) : ¬ IsSemialgebraicTables C := by
  refine isSemialgebraicTables_iff.not.2 ?_
  refine OQP34X.not_isSemialgebraic_multi_of_base (m := 0)
    (X := fun _ : Fin 2 => Fin 2) (A := fun _ : Fin 2 => Fin 3) ?_ C hq hqc
  intro C' h h'
  exact OQP34X.not_isSemialgebraic_two_three C' h h'

/-- Is $\mathcal C_{qa}$ semialgebraic for two parties with 2 settings and 3 outcomes each? No.
formal-conjectures states the question as this statement without the negation. -/
theorem oqp_34.variants.two_settings_three_outcomes :
    ¬ IsSemialgebraicTables (Cqa (fun _ : Fin 2 => Fin 2) (fun _ : Fin 2 => Fin 3)) := by
  refine isSemialgebraicTables_iff.not.2 ?_
  refine OQP34X.not_isSemialgebraic_multi_cqa_of_base (m := 0)
    (X := fun _ : Fin 2 => Fin 2) (A := fun _ : Fin 2 => Fin 3) ?_
  intro C' h h'
  exact OQP34X.not_isSemialgebraic_two_three C' h h'

/-- Take `m + 2` parties, each with a nonempty finite set of settings and a nonempty finite set of
outcomes. If two of them, `i` and `j`, have at least 3 settings and at least 2 outcomes each, then
no set of tables between $\mathcal C_q$ and $\mathcal C_{qc}$ is semialgebraic. -/
theorem oqp_34.variants.at_least_three_settings
    {m : ℕ} {X A : Fin (m + 2) → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (X i)] [∀ i, Nonempty (A i)] {i j : Fin (m + 2)} (hij : i ≠ j)
    (hXi : 3 ≤ Fintype.card (X i)) (hXj : 3 ≤ Fintype.card (X j))
    (hAi : 2 ≤ Fintype.card (A i)) (hAj : 2 ≤ Fintype.card (A j))
    (C : Set (Table X A)) (hq : Cq X A ⊆ C) (hqc : C ⊆ Cqc X A) : ¬ IsSemialgebraicTables C := by
  exact isSemialgebraicTables_iff.not.2 <|
    OQP34X.not_isSemialgebraic_multi_pair_three_settings hij hXi hXj hAi hAj C hq hqc

/-- In the situation of `oqp_34.variants.at_least_three_settings`, with the sets of settings and
outcomes in `Type`, $\mathcal C_{qa}$ is not semialgebraic. -/
theorem oqp_34.variants.at_least_three_settings_closure
    {m : ℕ} {X A : Fin (m + 2) → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (X i)] [∀ i, Nonempty (A i)] {i j : Fin (m + 2)} (hij : i ≠ j)
    (hXi : 3 ≤ Fintype.card (X i)) (hXj : 3 ≤ Fintype.card (X j))
    (hAi : 2 ≤ Fintype.card (A i)) (hAj : 2 ≤ Fintype.card (A j)) :
    ¬ IsSemialgebraicTables (Cqa X A) := by
  exact isSemialgebraicTables_iff.not.2 <|
    OQP34X.not_isSemialgebraic_multi_pair_cqa_three_settings hij hXi hXj hAi hAj

/-- Take `m + 2` parties, each with a nonempty finite set of settings and a nonempty finite set of
outcomes. If two of them, `i` and `j`, have at least 2 settings and at least 3 outcomes each, then
no set of tables between $\mathcal C_q$ and $\mathcal C_{qc}$ is semialgebraic. -/
theorem oqp_34.variants.at_least_three_outcomes
    {m : ℕ} {X A : Fin (m + 2) → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (X i)] [∀ i, Nonempty (A i)] {i j : Fin (m + 2)} (hij : i ≠ j)
    (hXi : 2 ≤ Fintype.card (X i)) (hXj : 2 ≤ Fintype.card (X j))
    (hAi : 3 ≤ Fintype.card (A i)) (hAj : 3 ≤ Fintype.card (A j))
    (C : Set (Table X A)) (hq : Cq X A ⊆ C) (hqc : C ⊆ Cqc X A) : ¬ IsSemialgebraicTables C := by
  exact isSemialgebraicTables_iff.not.2 <|
    OQP34X.not_isSemialgebraic_multi_pair_three_outcomes hij hXi hXj hAi hAj C hq hqc

/-- In the situation of `oqp_34.variants.at_least_three_outcomes`, with the sets of settings and
outcomes in `Type`, $\mathcal C_{qa}$ is not semialgebraic. -/
theorem oqp_34.variants.at_least_three_outcomes_closure
    {m : ℕ} {X A : Fin (m + 2) → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (X i)] [∀ i, Nonempty (A i)] {i j : Fin (m + 2)} (hij : i ≠ j)
    (hXi : 2 ≤ Fintype.card (X i)) (hXj : 2 ≤ Fintype.card (X j))
    (hAi : 3 ≤ Fintype.card (A i)) (hAj : 3 ≤ Fintype.card (A j)) :
    ¬ IsSemialgebraicTables (Cqa X A) := by
  exact isSemialgebraicTables_iff.not.2 <|
    OQP34X.not_isSemialgebraic_multi_pair_cqa_three_outcomes hij hXi hXj hAi hAj

/-- For two parties with four binary settings each, no set of tables between $\mathcal C_q$ and
$\mathcal C_{qc}$ is semialgebraic (Gao, Ji and Liu 2026, Corollary S8). This is the statement of
that name in formal-conjectures. Here it is a case of `oqp_34.variants.at_least_three_settings`. -/
theorem oqp_34.variants.four_binary_settings
    (C : Set (Table (fun _ : Fin 2 => Fin 4) (fun _ : Fin 2 => Fin 2)))
    (hq : Cq _ _ ⊆ C) (hqc : C ⊆ Cqc _ _) : ¬ IsSemialgebraicTables C := by
  exact oqp_34.variants.at_least_three_settings (m := 0) (i := 0) (j := 1) (by decide)
    (by simp) (by simp) (by simp) (by simp) C hq hqc

end OpenQuantumProblem34
