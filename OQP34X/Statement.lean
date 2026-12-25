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
# Definitions of the statements

The definitions are copied from `FormalConjectures/OpenQuantumProblems/34.lean` and
`FormalConjecturesForMathlib/Algebra/MvPolynomial/Semialgebraic.lean` of Google DeepMind's
formal-conjectures repository at commit `15bd5c6`. Changes: the import is replaced by `Mathlib`;
this docstring replaces the original one; the theorems of that file are left out.
`Challenge.lean` has the same text.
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

end OpenQuantumProblem34
