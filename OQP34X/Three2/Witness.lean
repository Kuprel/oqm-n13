/-
New file for the scenario with three settings and two outcomes per party. The structure of the
file and the proofs of `isSemialgebraic_gammaGraph`, `isFiniteUnionOfPointsAndIntervals_gammaSet32`
and `gammaSet32_finite` follow `OQP34/Witness.lean` (Copyright (c) 2026 Zayn Blore, Apache
License 2.0), with the test polynomial and the synchrony condition replaced.
-/
module

public import OQP34.Defs
public import OQP34.Witness

/-!
# The test polynomial for three settings and two outcomes

Settings `Fin 3`, outcomes `Fin 2`. For a correlation table `p` (entry `p x y a b`: Alice's
setting `x` and outcome `a`, Bob's setting `y` and outcome `b`) and a real `γ`,

`F(p, γ) = m₂(p) - 2 γ m₁(p) + γ²`,

* `m₁(p) = Σ_b p(1,b|0,0) + Σ_b p(1,b|1,0) + Σ_b p(1,b|2,0) + Σ_a p(a,1|0,2)`,
* `m₂(p) = m₁(p) + 2 [p(1,1|1,0) + p(1,1|2,0) + p(1,1|2,1) + p(1,1|0,2) + p(1,1|1,2) + p(1,1|2,2)]`.

In a commuting-operator model with `P_x = E x 1`, `Q_y = F y 1` and synchrony at the setting
pairs `(0,0)` and `(1,1)`, `F(p, γ) = ‖(P_0 + P_1 + P_2 + Q_2 - γ) ψ‖²`
(`OQP34X.norm_sq_eq_witnessF32`).

* `OQP34X.IsSync0011`: synchrony at the setting pairs `(0,0)` and `(1,1)` only.
* `OQP34X.gammaSet32`: the `γ` with `F(p, γ) = 0` for some such `p` in a given set.
* `OQP34X.isFiniteUnionOfPointsAndIntervals_gammaSet32`, `OQP34X.gammaSet32_finite`.
-/

@[expose] public section

noncomputable section

open CStarAlgebra MvPolynomial

namespace OQP34X

/-- Synchrony at the setting pairs `(0, 0)` and `(1, 1)`: there, unequal outcomes never occur. -/
def IsSync0011 (p : BipartiteCorrelation (Fin 3) (Fin 3) (Fin 2) (Fin 2)) : Prop :=
  (∀ a b : Fin 2, a ≠ b → p 0 0 a b = 0) ∧ (∀ a b : Fin 2, a ≠ b → p 1 1 a b = 0)

namespace Three2

/-- `m₁(p)`: the expectation of `P_0 + P_1 + P_2 + Q_2` as a linear function of the table. -/
def m1 (p : BipartiteCorrelation (Fin 3) (Fin 3) (Fin 2) (Fin 2)) : ℝ :=
  (∑ b : Fin 2, p 0 0 1 b) + (∑ b : Fin 2, p 1 0 1 b) + (∑ b : Fin 2, p 2 0 1 b) +
    ∑ a : Fin 2, p 0 2 a 1

/-- `m₂(p)`: the expectation of `(P_0 + P_1 + P_2 + Q_2)²` as a linear function of the table,
under synchrony at `(0, 0)` and `(1, 1)`. -/
def m2 (p : BipartiteCorrelation (Fin 3) (Fin 3) (Fin 2) (Fin 2)) : ℝ :=
  m1 p + 2 * (p 1 0 1 1 + p 2 0 1 1 + p 2 1 1 1 + p 0 2 1 1 + p 1 2 1 1 + p 2 2 1 1)

end Three2

/-- The test polynomial `F(p, γ) = m₂(p) - 2 γ m₁(p) + γ²`. -/
def witnessF32 (p : BipartiteCorrelation (Fin 3) (Fin 3) (Fin 2) (Fin 2)) (γ : ℝ) : ℝ :=
  Three2.m2 p - 2 * γ * Three2.m1 p + γ ^ 2

/-- `Γ(C)`: the values `γ` with `F(p, γ) = 0` for some `p ∈ C` synchronous at `(0, 0)` and
`(1, 1)`. -/
def gammaSet32 (C : Set (BipartiteCorrelation (Fin 3) (Fin 3) (Fin 2) (Fin 2))) : Set ℝ :=
  {γ | ∃ p ∈ C, IsSync0011 p ∧ witnessF32 p γ = 0}

theorem gammaSet32_mono {C C' : Set (BipartiteCorrelation (Fin 3) (Fin 3) (Fin 2) (Fin 2))}
    (h : C ⊆ C') : gammaSet32 C ⊆ gammaSet32 C' := by
  rintro γ ⟨p, hp, hs, hF⟩
  exact ⟨p, h hp, hs, hF⟩

/-! ### `F` as a polynomial in the flattened coordinates and `γ` -/

namespace Three2

/-- The coordinates of a correlation table in the scenario. -/
abbrev Coord : Type := Fin 3 × Fin 3 × Fin 2 × Fin 2

/-- The variables: `Sum.inl 0` is `γ`, `Sum.inr q` is the table entry at `q`. -/
abbrev Var : Type := Fin 1 ⊕ Coord

/-- The table with flattened coordinates `v ∘ Sum.inr`. -/
def tableOf (v : Var → ℝ) : BipartiteCorrelation (Fin 3) (Fin 3) (Fin 2) (Fin 2) :=
  (OQP34.behaviorFlattenEquiv (Fin 3) (Fin 3) (Fin 2) (Fin 2)).symm (v ∘ Sum.inr)

/-- The variable of the table entry `p x y a b`. -/
def entry (x y : Fin 3) (a b : Fin 2) : MvPolynomial Var ℝ := X (Sum.inr (x, y, a, b))

theorem eval_entry (v : Var → ℝ) (x y : Fin 3) (a b : Fin 2) :
    eval v (entry x y a b) = tableOf v x y a b := by
  simp only [entry, tableOf, eval_X, OQP34.behaviorFlattenEquiv_symm_apply, Function.comp_apply]

/-- `m₁` as a polynomial. -/
def m1Poly : MvPolynomial Var ℝ :=
  (∑ b : Fin 2, entry 0 0 1 b) + (∑ b : Fin 2, entry 1 0 1 b) + (∑ b : Fin 2, entry 2 0 1 b) +
    ∑ a : Fin 2, entry 0 2 a 1

/-- `m₂` as a polynomial. -/
def m2Poly : MvPolynomial Var ℝ :=
  m1Poly + 2 * (entry 1 0 1 1 + entry 2 0 1 1 + entry 2 1 1 1 + entry 0 2 1 1 + entry 1 2 1 1 +
    entry 2 2 1 1)

/-- `F` as a polynomial in the variables `Var`. -/
def witnessPoly : MvPolynomial Var ℝ :=
  m2Poly - 2 * X (Sum.inl 0) * m1Poly + X (Sum.inl 0) ^ 2

theorem eval_m1Poly (v : Var → ℝ) : eval v m1Poly = m1 (tableOf v) := by
  simp only [m1Poly, m1, map_add, map_sum, eval_entry]

theorem eval_m2Poly (v : Var → ℝ) : eval v m2Poly = m2 (tableOf v) := by
  simp only [m2Poly, m2, map_add, map_mul, map_ofNat, eval_m1Poly, eval_entry]

theorem eval_witnessPoly (v : Var → ℝ) :
    eval v witnessPoly = witnessF32 (tableOf v) (v (Sum.inl 0)) := by
  simp only [witnessPoly, witnessF32, map_add, map_sub, map_mul, map_pow, map_ofNat, eval_X,
    eval_m1Poly, eval_m2Poly]

/-! ### The graph -/

/-- The set of `v` whose table is a member of `C`, synchronous at `(0, 0)` and `(1, 1)`, with
`F = 0`. -/
def gammaGraph (C : Set (BipartiteCorrelation (Fin 3) (Fin 3) (Fin 2) (Fin 2))) :
    Set (Var → ℝ) :=
  {v | tableOf v ∈ C ∧ IsSync0011 (tableOf v) ∧ eval v witnessPoly = 0}

theorem isSemialgebraic_gammaGraph
    {C : Set (BipartiteCorrelation (Fin 3) (Fin 3) (Fin 2) (Fin 2))}
    (hC : OQP34.IsSemialgebraicBehaviorSet C) : TauCeti.IsSemialgebraic (gammaGraph C) := by
  classical
  -- membership in `C`
  have h1 : TauCeti.IsSemialgebraic {v : Var → ℝ | tableOf v ∈ C} := by
    have := (show TauCeti.IsSemialgebraic
      (OQP34.behaviorFlattenEquiv (Fin 3) (Fin 3) (Fin 2) (Fin 2) '' C) from hC).preimage_comp
        (Sum.inr : Coord → Var)
    convert this using 1
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image, tableOf]
    constructor
    · intro hv
      exact ⟨_, hv, by simp⟩
    · rintro ⟨p, hp, hpv⟩
      rw [← hpv]
      simpa using hp
  -- synchrony at one setting pair `(x, x)`
  have hsync : ∀ x : Fin 3, TauCeti.IsSemialgebraic
      {v : Var → ℝ | ∀ a b : Fin 2, a ≠ b → tableOf v x x a b = 0} := by
    intro x
    have : {v : Var → ℝ | ∀ a b : Fin 2, a ≠ b → tableOf v x x a b = 0} =
        ⋂ i : Fin 2 × Fin 2,
          (if i.1 ≠ i.2 then
            {v : Var → ℝ | eval v (X (Sum.inr (x, x, i.1, i.2))) = 0}
          else Set.univ) := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, tableOf,
        OQP34.behaviorFlattenEquiv_symm_apply, Function.comp_apply, Prod.forall]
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
  -- synchrony at `(0, 0)` and `(1, 1)`
  have h2 : TauCeti.IsSemialgebraic {v : Var → ℝ | IsSync0011 (tableOf v)} := by
    have h := (hsync 0).inter (hsync 1)
    exact h
  -- `F = 0`
  have h3 : TauCeti.IsSemialgebraic {v : Var → ℝ | eval v witnessPoly = 0} :=
    TauCeti.isSemialgebraic_eval_eq_zero _
  exact h1.inter (h2.inter h3)

end Three2

/-- If `C` is semialgebraic, `Γ(C)` is a finite union of points and open intervals. -/
theorem isFiniteUnionOfPointsAndIntervals_gammaSet32
    {C : Set (BipartiteCorrelation (Fin 3) (Fin 3) (Fin 2) (Fin 2))}
    (hC : OQP34.IsSemialgebraicBehaviorSet C) :
    (gammaSet32 C).IsFiniteUnionOfPointsAndIntervals := by
  have hproj := (Three2.isSemialgebraic_gammaGraph hC).setOf_exists_sumElim
  have hfin := hproj.isFiniteUnionOfPointsAndIntervals_fin_one
  convert hfin using 1
  ext γ
  simp only [gammaSet32, Three2.gammaGraph, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, hp, hs, hF⟩
    refine ⟨OQP34.behaviorFlattenEquiv (Fin 3) (Fin 3) (Fin 2) (Fin 2) p, ?_⟩
    have ht : Three2.tableOf
        (Sum.elim ![γ] (OQP34.behaviorFlattenEquiv (Fin 3) (Fin 3) (Fin 2) (Fin 2) p)) = p := by
      ext x y a b; rfl
    refine ⟨by rw [ht]; exact hp, by rw [ht]; exact hs, ?_⟩
    rw [Three2.eval_witnessPoly, ht]
    simpa using hF
  · rintro ⟨y, hp, hs, hF⟩
    refine ⟨_, hp, hs, ?_⟩
    rw [Three2.eval_witnessPoly] at hF
    simpa using hF

/-- If `C` is semialgebraic and every element of `Γ(C)` is rational, then `Γ(C)` is finite. -/
theorem gammaSet32_finite {C : Set (BipartiteCorrelation (Fin 3) (Fin 3) (Fin 2) (Fin 2))}
    (hC : OQP34.IsSemialgebraicBehaviorSet C)
    (hQ : ∀ γ ∈ gammaSet32 C, ∃ q : ℚ, γ = q) : (gammaSet32 C).Finite := by
  by_contra hinf
  obtain ⟨a, b, hab, hsub⟩ :=
    ((isFiniteUnionOfPointsAndIntervals_gammaSet32 hC).infinite_iff_exists_Ioo_subset).mp hinf
  obtain ⟨r, hr_irr, har, hrb⟩ := exists_irrational_btwn hab
  obtain ⟨q, hq⟩ := hQ r (hsub ⟨har, hrb⟩)
  exact hr_irr ⟨q, hq.symm⟩

end OQP34X
