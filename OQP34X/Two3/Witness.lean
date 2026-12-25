/-
Adapted from `OQP34/Witness.lean` of Zayn Blore's oqp34-lean
(Copyright (c) 2026 Zayn Blore, released under the Apache License 2.0).

What is new: the scenario has two settings per party (three outcomes), synchrony is asked for
only at the setting pair `(0, 0)` (`IsSync00`), and the test polynomial is the one of Theorem A of
`PROOF.md`: the second and first moments of `A_0 + A_1 + B_1`, where `B_1` is Bob's
unsynchronised weighted operator. The structure of the proofs is unchanged.
-/
module

public import OQP34.Witness

/-!
# Two settings, three outcomes: the test polynomial and the set of attainable γ

For a table `p` (`p x y a b`: `x` Alice's setting, `y` Bob's setting, `a` Alice's outcome, `b`
Bob's outcome) and a real `γ`, `witnessF23 p γ = m2 p - 2 γ m1 p + γ²`, where

* `m1 = Σ wt a p(a,b|0,0) + Σ wt a p(a,b|1,0) + Σ wt b p(a,b|0,1)`,
* `m2 = Σ wt a² p(a,b|0,0) + Σ wt a² p(a,b|1,0) + Σ wt b² p(a,b|0,1)
    + 2 Σ wt a wt b (p(a,b|1,0) + p(a,b|0,1) + p(a,b|1,1))`.

`gammaSet23 C` is the set of `γ` with `witnessF23 p γ = 0` for some `p ∈ C` that is synchronous
at the setting pair `(0, 0)`.
-/

@[expose] public section

noncomputable section

open CStarAlgebra MvPolynomial

namespace OQP34X

open OQP34

/-- Synchrony at the setting pair `(0, 0)` only. -/
def IsSync00 (p : BipartiteCorrelation (Fin 2) (Fin 2) OQP34.Outcome OQP34.Outcome) : Prop :=
  ∀ a b : OQP34.Outcome, a ≠ b → p 0 0 a b = 0

/-- The test polynomial `F(p, γ) = m2(p) - 2 γ m1(p) + γ²` of Theorem A of `PROOF.md`. -/
def witnessF23 (p : BipartiteCorrelation (Fin 2) (Fin 2) OQP34.Outcome OQP34.Outcome)
    (γ : ℝ) : ℝ :=
  ((∑ a, ∑ b, wt a * wt a * p 0 0 a b) + (∑ a, ∑ b, wt a * wt a * p 1 0 a b) +
      (∑ a, ∑ b, wt b * wt b * p 0 1 a b) +
      2 * (∑ a, ∑ b, wt a * wt b * (p 1 0 a b + p 0 1 a b + p 1 1 a b))) -
    2 * γ * ((∑ a, ∑ b, wt a * p 0 0 a b) + (∑ a, ∑ b, wt a * p 1 0 a b) +
      (∑ a, ∑ b, wt b * p 0 1 a b)) + γ ^ 2

/-- `Γ(C)`: the values `γ` with `F(p, γ) = 0` for some `p ∈ C` synchronous at `(0, 0)`. -/
def gammaSet23 (C : Set (BipartiteCorrelation (Fin 2) (Fin 2) OQP34.Outcome OQP34.Outcome)) :
    Set ℝ :=
  {γ | ∃ p ∈ C, IsSync00 p ∧ witnessF23 p γ = 0}

theorem gammaSet23_mono
    {C C' : Set (BipartiteCorrelation (Fin 2) (Fin 2) OQP34.Outcome OQP34.Outcome)}
    (h : C ⊆ C') : gammaSet23 C ⊆ gammaSet23 C' := by
  rintro γ ⟨p, hp, hs, hF⟩
  exact ⟨p, h hp, hs, hF⟩

/-! ### `F` as a polynomial in the flattened coordinates and `γ` -/

/-- The coordinates of a correlation table in the scenario. -/
abbrev Coord23 : Type := Fin 2 × Fin 2 × OQP34.Outcome × OQP34.Outcome

/-- The variables: `Sum.inl 0` is `γ`, `Sum.inr q` is the table entry at `q`. -/
abbrev Var23 : Type := Fin 1 ⊕ Coord23

/-- `F` as a polynomial in the variables `Var23`. -/
def witnessPoly23 : MvPolynomial Var23 ℝ :=
  ((∑ q : OQP34.Outcome × OQP34.Outcome,
        C (wt q.1 * wt q.1) * X (Sum.inr ((0 : Fin 2), (0 : Fin 2), q.1, q.2))) +
      (∑ q : OQP34.Outcome × OQP34.Outcome,
        C (wt q.1 * wt q.1) * X (Sum.inr ((1 : Fin 2), (0 : Fin 2), q.1, q.2))) +
      (∑ q : OQP34.Outcome × OQP34.Outcome,
        C (wt q.2 * wt q.2) * X (Sum.inr ((0 : Fin 2), (1 : Fin 2), q.1, q.2))) +
      2 * (∑ q : OQP34.Outcome × OQP34.Outcome, C (wt q.1 * wt q.2) *
        (X (Sum.inr ((1 : Fin 2), (0 : Fin 2), q.1, q.2)) +
          X (Sum.inr ((0 : Fin 2), (1 : Fin 2), q.1, q.2)) +
          X (Sum.inr ((1 : Fin 2), (1 : Fin 2), q.1, q.2))))) -
    2 * X (Sum.inl 0) * ((∑ q : OQP34.Outcome × OQP34.Outcome,
        C (wt q.1) * X (Sum.inr ((0 : Fin 2), (0 : Fin 2), q.1, q.2))) +
      (∑ q : OQP34.Outcome × OQP34.Outcome,
        C (wt q.1) * X (Sum.inr ((1 : Fin 2), (0 : Fin 2), q.1, q.2))) +
      (∑ q : OQP34.Outcome × OQP34.Outcome,
        C (wt q.2) * X (Sum.inr ((0 : Fin 2), (1 : Fin 2), q.1, q.2)))) + X (Sum.inl 0) ^ 2

/-- The table with flattened coordinates `v ∘ Sum.inr`. -/
def tableOf23 (v : Var23 → ℝ) :
    BipartiteCorrelation (Fin 2) (Fin 2) OQP34.Outcome OQP34.Outcome :=
  (behaviorFlattenEquiv (Fin 2) (Fin 2) OQP34.Outcome OQP34.Outcome).symm (v ∘ Sum.inr)

theorem eval_witnessPoly23 (v : Var23 → ℝ) :
    eval v witnessPoly23 = witnessF23 (tableOf23 v) (v (Sum.inl 0)) := by
  simp only [witnessPoly23, witnessF23, tableOf23, map_add, map_sub, map_mul, map_sum, map_pow,
    eval_C, eval_X, behaviorFlattenEquiv_symm_apply, Function.comp_apply]
  simp only [Fintype.sum_prod_type, map_ofNat]

/-! ### The γ-set of a semialgebraic set -/

/-- The set of `v` whose table is a member of `C`, synchronous at `(0, 0)`, with `F = 0`. -/
def gammaGraph23 (C : Set (BipartiteCorrelation (Fin 2) (Fin 2) OQP34.Outcome OQP34.Outcome)) :
    Set (Var23 → ℝ) :=
  {v | tableOf23 v ∈ C ∧ IsSync00 (tableOf23 v) ∧ eval v witnessPoly23 = 0}

theorem isSemialgebraic_gammaGraph23
    {C : Set (BipartiteCorrelation (Fin 2) (Fin 2) OQP34.Outcome OQP34.Outcome)}
    (hC : IsSemialgebraicBehaviorSet C) : TauCeti.IsSemialgebraic (gammaGraph23 C) := by
  classical
  -- membership in `C`
  have h1 : TauCeti.IsSemialgebraic {v : Var23 → ℝ | tableOf23 v ∈ C} := by
    have := (show TauCeti.IsSemialgebraic
      (behaviorFlattenEquiv (Fin 2) (Fin 2) OQP34.Outcome OQP34.Outcome '' C) from
        hC).preimage_comp (Sum.inr : Coord23 → Var23)
    convert this using 1
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image, tableOf23]
    constructor
    · intro hv
      exact ⟨_, hv, by simp⟩
    · rintro ⟨p, hp, hpv⟩
      rw [← hpv]
      simpa using hp
  -- synchrony at `(0, 0)`
  have h2 : TauCeti.IsSemialgebraic {v : Var23 → ℝ | IsSync00 (tableOf23 v)} := by
    have : {v : Var23 → ℝ | IsSync00 (tableOf23 v)} =
        ⋂ i : OQP34.Outcome × OQP34.Outcome,
          (if i.1 ≠ i.2 then
            {v : Var23 → ℝ | eval v (X (Sum.inr ((0 : Fin 2), (0 : Fin 2), i.1, i.2))) = 0}
          else Set.univ) := by
      ext v
      simp only [Set.mem_ofPred_eq, IsSync00, Set.mem_iInter, tableOf23,
        behaviorFlattenEquiv_symm_apply, Function.comp_apply, Prod.forall]
      constructor
      · intro h a b
        by_cases hab : a ≠ b
        · simpa [hab, eval_X] using h a b hab
        · simp [hab]
      · intro h a b hab
        simpa [hab, eval_X] using h a b
    rw [this]
    refine TauCeti.IsSemialgebraic.iInter fun i => ?_
    split_ifs
    · exact TauCeti.isSemialgebraic_eval_eq_zero _
    · exact TauCeti.isSemialgebraic_univ
  -- `F = 0`
  have h3 : TauCeti.IsSemialgebraic {v : Var23 → ℝ | eval v witnessPoly23 = 0} :=
    TauCeti.isSemialgebraic_eval_eq_zero _
  exact h1.inter (h2.inter h3)

/-- If `C` is semialgebraic, `Γ(C)` is a finite union of points and open intervals. -/
theorem isFiniteUnionOfPointsAndIntervals_gammaSet23
    {C : Set (BipartiteCorrelation (Fin 2) (Fin 2) OQP34.Outcome OQP34.Outcome)}
    (hC : OQP34.IsSemialgebraicBehaviorSet C) :
    (gammaSet23 C).IsFiniteUnionOfPointsAndIntervals := by
  have hproj := (isSemialgebraic_gammaGraph23 hC).setOf_exists_sumElim
  have hfin := hproj.isFiniteUnionOfPointsAndIntervals_fin_one
  convert hfin using 1
  ext γ
  simp only [gammaSet23, gammaGraph23, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, hp, hs, hF⟩
    refine ⟨behaviorFlattenEquiv (Fin 2) (Fin 2) OQP34.Outcome OQP34.Outcome p, ?_⟩
    have ht : tableOf23 (Sum.elim ![γ]
        (behaviorFlattenEquiv (Fin 2) (Fin 2) OQP34.Outcome OQP34.Outcome p)) = p := by
      ext x y a b; rfl
    refine ⟨by rw [ht]; exact hp, by rw [ht]; exact hs, ?_⟩
    rw [eval_witnessPoly23, ht]
    simpa using hF
  · rintro ⟨y, hp, hs, hF⟩
    refine ⟨_, hp, hs, ?_⟩
    rw [eval_witnessPoly23] at hF
    simpa using hF

/-- If `C` is semialgebraic and every element of `Γ(C)` is rational, then `Γ(C)` is finite. -/
theorem gammaSet23_finite
    {C : Set (BipartiteCorrelation (Fin 2) (Fin 2) OQP34.Outcome OQP34.Outcome)}
    (hC : OQP34.IsSemialgebraicBehaviorSet C)
    (hQ : ∀ γ ∈ gammaSet23 C, ∃ q : ℚ, γ = q) : (gammaSet23 C).Finite := by
  by_contra hinf
  obtain ⟨a, b, hab, hsub⟩ :=
    ((isFiniteUnionOfPointsAndIntervals_gammaSet23 hC).infinite_iff_exists_Ioo_subset).mp hinf
  obtain ⟨r, hr_irr, har, hrb⟩ := exists_irrational_btwn hab
  obtain ⟨q, hq⟩ := hQ r (hsub ⟨har, hrb⟩)
  exact hr_irr ⟨q, hq.symm⟩

end OQP34X
