/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Challenge: quantum correlations with 3 settings and 2 outcomes, or 2 settings and 3 outcomes

Parties share an entangled state. Each party chooses one of its settings and gets one of its
outcomes. The joint probabilities `p(a | x)` of the outcomes `a` for the settings `x` form a table.
`Cq` is the set of tables of finite-dimensional tensor-product strategies, `Cqa` its closure, and
`Cqc` the set of tables of commuting-operator strategies. Strategies use projective measurements
and unit vectors.

Open Quantum Problem 34 of the IQOQI Vienna list asks whether `Cqa` is semialgebraic in every
scenario. It is for two settings and two outcomes per party. It is not when two parties have at
least 4 settings and 2 outcomes each (M. Gao, Z. Ji and C. Liu, arXiv:2609.18865) or at least 3
settings and 3 outcomes each (Z. Blore, repository zblore/oqp34-lean). The first four statements
here are about two scenarios that these results leave open:

* `oqp_34.variants.three_settings_two_outcomes_between`: for two parties with 3 settings and 2
  outcomes each, no set of tables between `Cq` and `Cqc` is semialgebraic.
* `oqp_34.variants.three_settings_two_outcomes`: in that scenario `Cqa` is not semialgebraic.
* `oqp_34.variants.two_settings_three_outcomes_between`: for two parties with 2 settings and 3
  outcomes each, no set of tables between `Cq` and `Cqc` is semialgebraic.
* `oqp_34.variants.two_settings_three_outcomes`: in that scenario `Cqa` is not semialgebraic.

The next four say the same for every larger scenario, with any number of further parties:

* `oqp_34.variants.at_least_three_settings`, `oqp_34.variants.at_least_three_settings_closure`:
  two of the parties have at least 3 settings and at least 2 outcomes each.
* `oqp_34.variants.at_least_three_outcomes`, `oqp_34.variants.at_least_three_outcomes_closure`:
  two of the parties have at least 2 settings and at least 3 outcomes each.

The scenarios of the two earlier results are among those of `at_least_three_settings`. The last
statement is one of them, in the words of formal-conjectures:

* `oqp_34.variants.four_binary_settings`: for two parties with four binary settings each, no set
  of tables between `Cq` and `Cqc` is semialgebraic (Gao, Ji and Liu, Corollary S8).

With the positive answer for two settings and two outcomes, the question is settled for two
parties whenever both have the same number of settings and the same number of outcomes: `Cqa` is
semialgebraic exactly when there are at most two settings and two outcomes, or only one setting
or one outcome (then `Cqa` is a polytope; that case is not formalised here).

The formal-conjectures file states `oqp_34.variants.three_settings_two_outcomes` and
`oqp_34.variants.two_settings_three_outcomes` as open questions, in the form
`IsSemialgebraicTables (Cqa ..)`. The answer to both is no, so the statements of those names here
are the negations. `oqp_34.variants.four_binary_settings` is stated as in that file. The other six
statements are not in that file.

The problem is posed for general measurements and density operators. They give the same closure by
standard arguments (dilation of the measurements and purification of the state), which are not
formalised.

The definitions are copied from `FormalConjectures/OpenQuantumProblems/34.lean` and
`FormalConjecturesForMathlib/Algebra/MvPolynomial/Semialgebraic.lean` of Google DeepMind's
formal-conjectures repository at commit `15bd5c6`. Changes: the import is replaced by `Mathlib`;
this docstring replaces the original one; the theorems of that file are left out, except
that the statement of `oqp_34.variants.four_binary_settings` is copied and the statements for more
parties are adapted from its `oqp_34.variants.many_parties` and `many_parties_closure`.

Each `sorry` marks a statement to be proved; it is not a proof.
-/

@[expose] public section

open scoped InnerProductSpace

/-- A set of real vectors with coordinates indexed by `σ` is semialgebraic if it is a finite
Boolean combination of sets `{v | f(v) = 0}` and `{v | 0 < f(v)}`, where `f` is a real polynomial
in the coordinates. Mathlib's `generateSetAlgebra` closes a family of sets under complements and
finite unions. -/
def IsSemialgebraic {σ : Type*} (S : Set (σ → ℝ)) : Prop :=
  S ∈ MeasureTheory.generateSetAlgebra
    (Set.range (fun f : MvPolynomial σ ℝ => {v | MvPolynomial.eval v f = 0}) ∪
      Set.range (fun f : MvPolynomial σ ℝ => {v | 0 < MvPolynomial.eval v f}))

noncomputable section

namespace OpenQuantumProblem34

/-! ### Tables and semialgebraic sets of tables -/

/-- A table of joint probabilities `p(a | x)` for `n` parties, where party `i` has settings `X i`
and outcomes `A i`. The type contains every real table; that the entries are probabilities comes
from membership in `Cq`, `Cqa` or `Cqc`. -/
abbrev Table {n : ℕ} (X A : Fin n → Type*) : Type _ :=
  ((i : Fin n) → X i) → ((i : Fin n) → A i) → ℝ

/-- A set of tables is semialgebraic if it is semialgebraic as a set of real vectors, with one
coordinate for each entry `(x, a)` of the table. -/
def IsSemialgebraicTables {n : ℕ} {X A : Fin n → Type*} (C : Set (Table X A)) : Prop :=
  IsSemialgebraic ((fun (p : Table X A) (q : ((i : Fin n) → X i) × ((i : Fin n) → A i)) =>
    p q.1 q.2) '' C)

/-! ### Measurements and strategies -/

/-- A projective measurement for each setting: for every setting `x` the operators `E x a` are
orthogonal projections, projections for different outcomes are orthogonal to each other, and they
sum to the identity. -/
def IsProjectiveMeasurement {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {X A : Type*} [Fintype A] (E : X → A → H →L[ℂ] H) : Prop :=
  (∀ x a, IsStarProjection (E x a)) ∧ (∀ x a b, a ≠ b → E x a * E x b = 0) ∧
    ∀ x, ∑ a, E x a = 1

/-- The Born rule: `p(a | x) = Re ⟪ξ, E 0 (x 0) (a 0) ⋯ E (n-1) (x (n-1)) (a (n-1)) ξ⟫`. In `Cq`
and `Cqc` the operators of different parties commute, so their order does not matter and the
inner product is a real number in `[0, 1]`. -/
def bornTable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}
    {X A : Fin n → Type*} (E : (i : Fin n) → X i → A i → H →L[ℂ] H) (ξ : H) : Table X A :=
  fun x a => (⟪ξ, (List.ofFn fun i => E i (x i) (a i)).prod ξ⟫_ℂ).re

/-- The tensor product `ℂ^(d 0) ⊗ ⋯ ⊗ ℂ^(d (n-1))`, as the space of vectors with one coordinate
for each choice of a basis vector for every party. -/
abbrev JointSpace {n : ℕ} (d : Fin n → ℕ) : Type :=
  EuclideanSpace ℂ ((i : Fin n) → Fin (d i))

/-- Party `i`'s operator `T` acting on the joint space, with the identity on the other parties: it
applies `T` to the coordinate of party `i` and leaves the other coordinates fixed. -/
def onParty {n : ℕ} {d : Fin n → ℕ} (i : Fin n)
    (T : EuclideanSpace ℂ (Fin (d i)) →L[ℂ] EuclideanSpace ℂ (Fin (d i))) :
    JointSpace d →L[ℂ] JointSpace d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ => WithLp.toLp 2 fun p =>
        T (WithLp.toLp 2 fun k => ξ (Function.update p i k)) (p i)
      map_add' := fun ξ η => by
        ext p; exact congrFun (congrArg WithLp.ofLp (map_add T
          (WithLp.toLp 2 fun k => ξ (Function.update p i k))
          (WithLp.toLp 2 fun k => η (Function.update p i k)))) (p i)
      map_smul' := fun c ξ => by
        ext p; exact congrFun (congrArg WithLp.ofLp (map_smul T c
          (WithLp.toLp 2 fun k => ξ (Function.update p i k)))) (p i) }

section Sets

variable {n : ℕ} (X A : Fin n → Type*) [∀ i, Fintype (A i)]

/-- $\mathcal C_q$: party `i` has a space `ℂ^(d i)` of some finite dimension `d i ≥ 1` and a
projective measurement on it for each setting, and the parties share a unit vector in the tensor
product. -/
def Cq : Set (Table X A) :=
  {p | ∃ d : Fin n → ℕ, (∀ i, 1 ≤ d i) ∧
    ∃ (E : (i : Fin n) → X i → A i →
        EuclideanSpace ℂ (Fin (d i)) →L[ℂ] EuclideanSpace ℂ (Fin (d i)))
      (ξ : JointSpace d),
      (∀ i, IsProjectiveMeasurement (E i)) ∧ ‖ξ‖ = 1 ∧
      p = bornTable (fun i x a => onParty i (E i x a)) ξ}

/-- $\mathcal C_{qa}$: the closure of $\mathcal C_q$, in the space of all tables. -/
def Cqa : Set (Table X A) := closure (Cq X A)

/-- $\mathcal C_{qc}$: all the parties measure one Hilbert space, of any dimension. Each party has
a projective measurement for each setting, operators of different parties commute, and the state
is a unit vector. (The space is in `Type`. For finitely many settings this is no restriction,
because the closed span of the vectors that the operators make from `ξ` is separable.) -/
def Cqc : Set (Table X A) :=
  {p | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (E : (i : Fin n) → X i → A i → H →L[ℂ] H) (ξ : H),
      (∀ i, IsProjectiveMeasurement (E i)) ∧
      (∀ i j, i ≠ j → ∀ x y a b, E i x a * E j y b = E j y b * E i x a) ∧
      ‖ξ‖ = 1 ∧ p = bornTable E ξ}

end Sets

/-! ### The statements -/

/-- For two parties with 3 settings and 2 outcomes each, no set of tables between $\mathcal C_q$
and $\mathcal C_{qc}$ is semialgebraic. -/
theorem oqp_34.variants.three_settings_two_outcomes_between
    (C : Set (Table (fun _ : Fin 2 => Fin 3) (fun _ : Fin 2 => Fin 2)))
    (hq : Cq _ _ ⊆ C) (hqc : C ⊆ Cqc _ _) : ¬ IsSemialgebraicTables C := by
  sorry

/-- Is $\mathcal C_{qa}$ semialgebraic for two parties with 3 settings and 2 outcomes each? No.
formal-conjectures states the question as this statement without the negation. -/
theorem oqp_34.variants.three_settings_two_outcomes :
    ¬ IsSemialgebraicTables (Cqa (fun _ : Fin 2 => Fin 3) (fun _ : Fin 2 => Fin 2)) := by
  sorry

/-- For two parties with 2 settings and 3 outcomes each, no set of tables between $\mathcal C_q$
and $\mathcal C_{qc}$ is semialgebraic. -/
theorem oqp_34.variants.two_settings_three_outcomes_between
    (C : Set (Table (fun _ : Fin 2 => Fin 2) (fun _ : Fin 2 => Fin 3)))
    (hq : Cq _ _ ⊆ C) (hqc : C ⊆ Cqc _ _) : ¬ IsSemialgebraicTables C := by
  sorry

/-- Is $\mathcal C_{qa}$ semialgebraic for two parties with 2 settings and 3 outcomes each? No.
formal-conjectures states the question as this statement without the negation. -/
theorem oqp_34.variants.two_settings_three_outcomes :
    ¬ IsSemialgebraicTables (Cqa (fun _ : Fin 2 => Fin 2) (fun _ : Fin 2 => Fin 3)) := by
  sorry

/-- Take `m + 2` parties, each with a nonempty finite set of settings and a nonempty finite set of
outcomes. If two of them, `i` and `j`, have at least 3 settings and at least 2 outcomes each, then
no set of tables between $\mathcal C_q$ and $\mathcal C_{qc}$ is semialgebraic. -/
theorem oqp_34.variants.at_least_three_settings
    {m : ℕ} {X A : Fin (m + 2) → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (X i)] [∀ i, Nonempty (A i)] {i j : Fin (m + 2)} (hij : i ≠ j)
    (hXi : 3 ≤ Fintype.card (X i)) (hXj : 3 ≤ Fintype.card (X j))
    (hAi : 2 ≤ Fintype.card (A i)) (hAj : 2 ≤ Fintype.card (A j))
    (C : Set (Table X A)) (hq : Cq X A ⊆ C) (hqc : C ⊆ Cqc X A) : ¬ IsSemialgebraicTables C := by
  sorry

/-- In the situation of `oqp_34.variants.at_least_three_settings`, with the sets of settings and
outcomes in `Type`, $\mathcal C_{qa}$ is not semialgebraic. -/
theorem oqp_34.variants.at_least_three_settings_closure
    {m : ℕ} {X A : Fin (m + 2) → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (X i)] [∀ i, Nonempty (A i)] {i j : Fin (m + 2)} (hij : i ≠ j)
    (hXi : 3 ≤ Fintype.card (X i)) (hXj : 3 ≤ Fintype.card (X j))
    (hAi : 2 ≤ Fintype.card (A i)) (hAj : 2 ≤ Fintype.card (A j)) :
    ¬ IsSemialgebraicTables (Cqa X A) := by
  sorry

/-- Take `m + 2` parties, each with a nonempty finite set of settings and a nonempty finite set of
outcomes. If two of them, `i` and `j`, have at least 2 settings and at least 3 outcomes each, then
no set of tables between $\mathcal C_q$ and $\mathcal C_{qc}$ is semialgebraic. -/
theorem oqp_34.variants.at_least_three_outcomes
    {m : ℕ} {X A : Fin (m + 2) → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (X i)] [∀ i, Nonempty (A i)] {i j : Fin (m + 2)} (hij : i ≠ j)
    (hXi : 2 ≤ Fintype.card (X i)) (hXj : 2 ≤ Fintype.card (X j))
    (hAi : 3 ≤ Fintype.card (A i)) (hAj : 3 ≤ Fintype.card (A j))
    (C : Set (Table X A)) (hq : Cq X A ⊆ C) (hqc : C ⊆ Cqc X A) : ¬ IsSemialgebraicTables C := by
  sorry

/-- In the situation of `oqp_34.variants.at_least_three_outcomes`, with the sets of settings and
outcomes in `Type`, $\mathcal C_{qa}$ is not semialgebraic. -/
theorem oqp_34.variants.at_least_three_outcomes_closure
    {m : ℕ} {X A : Fin (m + 2) → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (X i)] [∀ i, Nonempty (A i)] {i j : Fin (m + 2)} (hij : i ≠ j)
    (hXi : 2 ≤ Fintype.card (X i)) (hXj : 2 ≤ Fintype.card (X j))
    (hAi : 3 ≤ Fintype.card (A i)) (hAj : 3 ≤ Fintype.card (A j)) :
    ¬ IsSemialgebraicTables (Cqa X A) := by
  sorry

/-- For two parties with four binary settings each, no set of tables between $\mathcal C_q$ and
$\mathcal C_{qc}$ is semialgebraic (Gao, Ji and Liu 2026, Corollary S8). This is the statement of
that name in formal-conjectures. Here it is a case of `oqp_34.variants.at_least_three_settings`. -/
theorem oqp_34.variants.four_binary_settings
    (C : Set (Table (fun _ : Fin 2 => Fin 4) (fun _ : Fin 2 => Fin 2)))
    (hq : Cq _ _ ⊆ C) (hqc : C ⊆ Cqc _ _) : ¬ IsSemialgebraicTables C := by
  sorry

end OpenQuantumProblem34
