/-
Released under the Apache License 2.0.

The proofs in this file are those of `OQP34.not_isSemialgebraic_of_three_le` in
`OQP34/MoreSettings.lean` and of `OQP34.not_isSemialgebraic_multi_pair` and
`OQP34.not_isSemialgebraic_multi_pair_cqa` in `OQP34/MoreParties.lean` (Copyright (c) 2026 Zayn
Blore, Apache License 2.0), with the two-party theorem for 3 settings and 3 outcomes replaced by a
hypothesis about any alphabets.
-/
module

public import OQP34X.Bridge
public import OQP34X.Two3.Theorem
public import OQP34X.Three2.Theorem

/-!
# Larger alphabets and more parties

A two-party statement for small alphabets gives the same statement for all larger alphabets and
for any number of further parties.

Let `hbase` say that no set between the two-party `C_q` and `C_qc` for the alphabets `X₀`, `Y₀`
(settings) and `A₀`, `B₀` (outcomes) is semialgebraic. Take larger alphabets `X`, `Y`, `A`, `B`.
The map `OQP34.pushCorr` restricts a table to the settings in the image of injections `X₀ → X` and
`Y₀ → Y` and merges outcomes along maps `A → A₀` and `B → B₀`. It is linear, it maps `C_qc` into
`C_qc`, and its image of every set that contains `C_q` contains the `C_q` of the small alphabets.
So a semialgebraic set between `C_q` and `C_qc` for the larger alphabets would give one for the
small alphabets (`not_isSemialgebraic_of_base`). `OQP34.MoreParties` then adds parties.

* `not_isSemialgebraic_multi_pair_three_settings` and
  `not_isSemialgebraic_multi_pair_cqa_three_settings`: two of the parties have at least 3 settings
  and at least 2 outcomes each.
* `not_isSemialgebraic_multi_pair_three_outcomes` and
  `not_isSemialgebraic_multi_pair_cqa_three_outcomes`: two of the parties have at least 2 settings
  and at least 3 outcomes each.
-/

@[expose] public section

noncomputable section

open CStarAlgebra ContinuousLinearMap OQP34

namespace OQP34X

/-- A finite type with at least as many elements as the nonempty finite type `S` receives `S`
with a left inverse. -/
theorem exists_retract_of_card_le {S T : Type*} [Fintype S] [Fintype T] [Nonempty S]
    (h : Fintype.card S ≤ Fintype.card T) : ∃ (j : S → T) (r : T → S), ∀ s, r (j s) = s := by
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨j, Function.invFun j, Function.leftInverse_invFun j.injective⟩

/-- **Larger alphabets, two parties.** If no set between `C_q` and `C_qc` is semialgebraic for the
alphabets `X₀`, `Y₀`, `A₀`, `B₀`, then the same holds for all alphabets that are at least as
large. -/
theorem not_isSemialgebraic_of_base {X₀ Y₀ A₀ B₀ : Type*} [Fintype X₀] [Fintype Y₀] [Fintype A₀]
    [Fintype B₀] [Nonempty X₀] [Nonempty Y₀] [Nonempty A₀] [Nonempty B₀]
    (hbase : ∀ C' : Set (BipartiteCorrelation X₀ Y₀ A₀ B₀),
      FiniteTensorCorrelations X₀ Y₀ A₀ B₀ ⊆ C' →
      C' ⊆ CommutingOperatorCorrelations X₀ Y₀ A₀ B₀ → ¬IsSemialgebraicBehaviorSet C')
    {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (hX : Fintype.card X₀ ≤ Fintype.card X) (hY : Fintype.card Y₀ ≤ Fintype.card Y)
    (hA : Fintype.card A₀ ≤ Fintype.card A) (hB : Fintype.card B₀ ≤ Fintype.card B)
    (C : Set (BipartiteCorrelation X Y A B))
    (hq : FiniteTensorCorrelations X Y A B ⊆ C) (hqc : C ⊆ CommutingOperatorCorrelations X Y A B) :
    ¬IsSemialgebraicBehaviorSet C := by
  classical
  intro hC
  -- injections of the small alphabets and their left inverses
  obtain ⟨jX, σX, hX'⟩ := exists_retract_of_card_le hX
  obtain ⟨jY, σY, hY'⟩ := exists_retract_of_card_le hY
  obtain ⟨kA, mA, hA'⟩ := exists_retract_of_card_le hA
  obtain ⟨kB, mB, hB'⟩ := exists_retract_of_card_le hB
  refine hbase (pushCorr jX jY mA mB '' C) ?_ ?_ (isSemialgebraic_image_pushCorr jX jY mA mB hC)
  · intro p hp
    obtain ⟨dA, dB, h1, h2, E, F, ξ, hE, hF, hξ, rfl⟩ := hp
    refine ⟨pvmCorrelationTable (fun x a => tensorLeftCLM (dB := dB) (pushPVM σX kA E x a))
      (fun y b => tensorRightCLM (dA := dA) (pushPVM σY kB F y b)) ξ,
      hq ⟨dA, dB, h1, h2, pushPVM σX kA E, pushPVM σY kB F, ξ,
        isCompletePVMSystem_pushPVM hE σX kA, isCompletePVMSystem_pushPVM hF σY kB, hξ, rfl⟩, ?_⟩
    have hL : (fun x a => tensorLeftCLM (dB := dB) (pushPVM σX kA E x a)) =
        pushPVM σX kA (fun x a => tensorLeftCLM (dB := dB) (E x a)) := by
      funext x a; simp only [pushPVM, tensorLeftCLM_sum]
    have hR : (fun y b => tensorRightCLM (dA := dA) (pushPVM σY kB F y b)) =
        pushPVM σY kB (fun y b => tensorRightCLM (dA := dA) (F y b)) := by
      funext y b; simp only [pushPVM, tensorRightCLM_sum]
    have hXid : σX ∘ jX = fun x => x := funext hX'
    have hYid : σY ∘ jY = fun y => y := funext hY'
    have hAid : mA ∘ kA = fun a => a := funext hA'
    have hBid : mB ∘ kB = fun b => b := funext hB'
    rw [hL, hR, ← pvmCorrelationTable_pushPVM, pushPVM_pushPVM, pushPVM_pushPVM, hXid, hYid, hAid,
      hBid, pushPVM_id, pushPVM_id]
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨H, i1, i2, i3, E, F, ξ, hE, hF, hcomm, hξ, rfl⟩ := hqc hp
    exact ⟨H, i1, i2, i3, pushPVM jX mA E, pushPVM jY mB F, ξ,
      isCompletePVMSystem_pushPVM hE jX mA, isCompletePVMSystem_pushPVM hF jY mB,
      commute_pushPVM hcomm jX mA jY mB, hξ, (pvmCorrelationTable_pushPVM E F ξ jX jY mA mB).symm⟩

/-- **Larger alphabets, any pair of parties.** Take `m + 2` parties with nonempty finite sets of
settings and outcomes. If no set between the two-party `C_q` and `C_qc` is semialgebraic for the
alphabets `X₀`, `Y₀`, `A₀`, `B₀`, and the alphabets of two distinct parties `i` and `j` are at
least as large, then no set between the `(m + 2)`-party `C_q` and `C_qc` is semialgebraic. -/
theorem not_isSemialgebraic_multi_pair_of_base {X₀ Y₀ A₀ B₀ : Type*} [Fintype X₀] [Fintype Y₀]
    [Fintype A₀] [Fintype B₀] [Nonempty X₀] [Nonempty Y₀] [Nonempty A₀] [Nonempty B₀]
    (hbase : ∀ C' : Set (BipartiteCorrelation X₀ Y₀ A₀ B₀),
      FiniteTensorCorrelations X₀ Y₀ A₀ B₀ ⊆ C' →
      C' ⊆ CommutingOperatorCorrelations X₀ Y₀ A₀ B₀ → ¬IsSemialgebraicBehaviorSet C')
    {m : ℕ} {X A : Fin (m + 2) → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (X i)] [∀ i, Nonempty (A i)]
    {i j : Fin (m + 2)} (hij : i ≠ j)
    (hXi : Fintype.card X₀ ≤ Fintype.card (X i)) (hXj : Fintype.card Y₀ ≤ Fintype.card (X j))
    (hAi : Fintype.card A₀ ≤ Fintype.card (A i)) (hAj : Fintype.card B₀ ≤ Fintype.card (A j))
    (C : Set (MultiCorrelation X A)) (hq : MultiFiniteTensorCorrelations X A ⊆ C)
    (hqc : C ⊆ MultiCommutingOperatorCorrelations X A) :
    ¬IsSemialgebraicMultiSet C := by
  obtain ⟨τ, h0, h1⟩ := exists_perm_zero_one hij
  have e0 : Fintype.card X₀ ≤ Fintype.card (X (τ 0)) := by rw [h0]; exact hXi
  have e1 : Fintype.card Y₀ ≤ Fintype.card (X (τ 1)) := by rw [h1]; exact hXj
  have e2 : Fintype.card A₀ ≤ Fintype.card (A (τ 0)) := by rw [h0]; exact hAi
  have e3 : Fintype.card B₀ ≤ Fintype.card (A (τ 1)) := by rw [h1]; exact hAj
  intro hC
  refine not_isSemialgebraic_multi_of_base (X := fun k => X (τ k)) (A := fun k => A (τ k))
    (fun C' h h' => not_isSemialgebraic_of_base hbase e0 e1 e2 e3 C' h h')
    (relabel τ '' C) (cq_subset_image_relabel τ hq) ?_ (isSemialgebraic_image_relabel τ hC)
  rintro _ ⟨p, hp, rfl⟩
  exact relabel_mem_cqc τ (hqc hp)

/-- **Larger alphabets, any pair of parties, the closure.** In the situation of
`not_isSemialgebraic_multi_pair_of_base`, with the alphabets of the `m + 2` parties in `Type`,
the `(m + 2)`-party `C_qa` is not semialgebraic. -/
theorem not_isSemialgebraic_multi_pair_cqa_of_base {X₀ Y₀ A₀ B₀ : Type*} [Fintype X₀]
    [Fintype Y₀] [Fintype A₀] [Fintype B₀] [Nonempty X₀] [Nonempty Y₀] [Nonempty A₀] [Nonempty B₀]
    (hbase : ∀ C' : Set (BipartiteCorrelation X₀ Y₀ A₀ B₀),
      FiniteTensorCorrelations X₀ Y₀ A₀ B₀ ⊆ C' →
      C' ⊆ CommutingOperatorCorrelations X₀ Y₀ A₀ B₀ → ¬IsSemialgebraicBehaviorSet C')
    {m : ℕ} {X A : Fin (m + 2) → Type}
    [∀ i, Fintype (X i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (X i)] [∀ i, Nonempty (A i)]
    {i j : Fin (m + 2)} (hij : i ≠ j)
    (hXi : Fintype.card X₀ ≤ Fintype.card (X i)) (hXj : Fintype.card Y₀ ≤ Fintype.card (X j))
    (hAi : Fintype.card A₀ ≤ Fintype.card (A i)) (hAj : Fintype.card B₀ ≤ Fintype.card (A j)) :
    ¬IsSemialgebraicMultiSet (MultiApproxTensorCorrelations X A) := by
  obtain ⟨τ, h0, h1⟩ := exists_perm_zero_one hij
  have e0 : Fintype.card X₀ ≤ Fintype.card (X (τ 0)) := by rw [h0]; exact hXi
  have e1 : Fintype.card Y₀ ≤ Fintype.card (X (τ 1)) := by rw [h1]; exact hXj
  have e2 : Fintype.card A₀ ≤ Fintype.card (A (τ 0)) := by rw [h0]; exact hAi
  have e3 : Fintype.card B₀ ≤ Fintype.card (A (τ 1)) := by rw [h1]; exact hAj
  intro hC
  refine not_isSemialgebraic_multi_of_subset_cqa_of_base (X := fun k => X (τ k))
    (A := fun k => A (τ k)) (fun C' h h' => not_isSemialgebraic_of_base hbase e0 e1 e2 e3 C' h h')
    (relabel τ '' MultiApproxTensorCorrelations X A)
    (cq_subset_image_relabel τ subset_closure) ?_ (isSemialgebraic_image_relabel τ hC)
  exact (image_closure_subset_closure_image (continuous_relabel τ)).trans
    (closure_mono (by rintro _ ⟨p, hp, rfl⟩; exact relabel_mem_cq τ hp))

/-! ### The two cases -/

section Cases

variable {m : ℕ}

/-- Take `m + 2` parties with nonempty finite sets of settings and outcomes. If two distinct
parties each have at least 3 settings and at least 2 outcomes, then no set between `C_q` and
`C_qc` is semialgebraic. -/
theorem not_isSemialgebraic_multi_pair_three_settings {X A : Fin (m + 2) → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (X i)] [∀ i, Nonempty (A i)]
    {i j : Fin (m + 2)} (hij : i ≠ j)
    (hXi : 3 ≤ Fintype.card (X i)) (hXj : 3 ≤ Fintype.card (X j))
    (hAi : 2 ≤ Fintype.card (A i)) (hAj : 2 ≤ Fintype.card (A j))
    (C : Set (MultiCorrelation X A)) (hq : MultiFiniteTensorCorrelations X A ⊆ C)
    (hqc : C ⊆ MultiCommutingOperatorCorrelations X A) :
    ¬IsSemialgebraicMultiSet C :=
  not_isSemialgebraic_multi_pair_of_base not_isSemialgebraic_three_two hij
    (by rw [Fintype.card_fin]; exact hXi) (by rw [Fintype.card_fin]; exact hXj)
    (by rw [Fintype.card_fin]; exact hAi) (by rw [Fintype.card_fin]; exact hAj) C hq hqc

/-- In the situation of `not_isSemialgebraic_multi_pair_three_settings`, with the alphabets in
`Type`, `C_qa` is not semialgebraic. -/
theorem not_isSemialgebraic_multi_pair_cqa_three_settings {X A : Fin (m + 2) → Type}
    [∀ i, Fintype (X i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (X i)] [∀ i, Nonempty (A i)]
    {i j : Fin (m + 2)} (hij : i ≠ j)
    (hXi : 3 ≤ Fintype.card (X i)) (hXj : 3 ≤ Fintype.card (X j))
    (hAi : 2 ≤ Fintype.card (A i)) (hAj : 2 ≤ Fintype.card (A j)) :
    ¬IsSemialgebraicMultiSet (MultiApproxTensorCorrelations X A) :=
  not_isSemialgebraic_multi_pair_cqa_of_base not_isSemialgebraic_three_two hij
    (by rw [Fintype.card_fin]; exact hXi) (by rw [Fintype.card_fin]; exact hXj)
    (by rw [Fintype.card_fin]; exact hAi) (by rw [Fintype.card_fin]; exact hAj)

/-- Take `m + 2` parties with nonempty finite sets of settings and outcomes. If two distinct
parties each have at least 2 settings and at least 3 outcomes, then no set between `C_q` and
`C_qc` is semialgebraic. -/
theorem not_isSemialgebraic_multi_pair_three_outcomes {X A : Fin (m + 2) → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (X i)] [∀ i, Nonempty (A i)]
    {i j : Fin (m + 2)} (hij : i ≠ j)
    (hXi : 2 ≤ Fintype.card (X i)) (hXj : 2 ≤ Fintype.card (X j))
    (hAi : 3 ≤ Fintype.card (A i)) (hAj : 3 ≤ Fintype.card (A j))
    (C : Set (MultiCorrelation X A)) (hq : MultiFiniteTensorCorrelations X A ⊆ C)
    (hqc : C ⊆ MultiCommutingOperatorCorrelations X A) :
    ¬IsSemialgebraicMultiSet C :=
  not_isSemialgebraic_multi_pair_of_base not_isSemialgebraic_two_three hij
    (by rw [Fintype.card_fin]; exact hXi) (by rw [Fintype.card_fin]; exact hXj)
    (by rw [Fintype.card_fin]; exact hAi) (by rw [Fintype.card_fin]; exact hAj) C hq hqc

/-- In the situation of `not_isSemialgebraic_multi_pair_three_outcomes`, with the alphabets in
`Type`, `C_qa` is not semialgebraic. -/
theorem not_isSemialgebraic_multi_pair_cqa_three_outcomes {X A : Fin (m + 2) → Type}
    [∀ i, Fintype (X i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (X i)] [∀ i, Nonempty (A i)]
    {i j : Fin (m + 2)} (hij : i ≠ j)
    (hXi : 2 ≤ Fintype.card (X i)) (hXj : 2 ≤ Fintype.card (X j))
    (hAi : 3 ≤ Fintype.card (A i)) (hAj : 3 ≤ Fintype.card (A j)) :
    ¬IsSemialgebraicMultiSet (MultiApproxTensorCorrelations X A) :=
  not_isSemialgebraic_multi_pair_cqa_of_base not_isSemialgebraic_two_three hij
    (by rw [Fintype.card_fin]; exact hXi) (by rw [Fintype.card_fin]; exact hXj)
    (by rw [Fintype.card_fin]; exact hAi) (by rw [Fintype.card_fin]; exact hAj)

end Cases

end OQP34X
