/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors

Vendored from Tau Ceti, revision d91980bdc255e6e50506be147ad9bcb88eb9fcc0:
  TauCeti/Analysis/CStarAlgebra/GNS/Basic.lean (section `Unital`)
Only the six declarations needed by `OQP34.PaperLib.ApproxSubsetCommuting` are kept
(`gnsVector`, `gnsVector_def`, `gnsNonUnitalStarAlgHom_apply_gnsVector`, `inner_gnsVector_coe`,
`norm_gnsVector_sq`, `norm_gnsVector`), with their statements, proofs and docstrings unchanged.
The imports are reduced to Mathlib modules, the module docstring and this note are new.
Reason for vendoring: with this excerpt the project uses Tau Ceti only for real algebraic
geometry. The excerpt compiles with Mathlib v4.38.0-rc2.
-/
module

public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Positive
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap

/-!
# The GNS cyclic vector (vendored excerpt)

For a unital C⋆-algebra, `PositiveLinearMap.gnsVector` is the class of the unit in the GNS Hilbert
space of a positive functional. Its vector functional recovers the functional, and it has norm one
when the functional is normalized.
-/

public section

open scoped ComplexOrder NNReal

namespace PositiveLinearMap

section Unital

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- The canonical cyclic vector of the GNS representation of a positive functional: the class
of the unit. It is a unit vector precisely when the functional is normalized. -/
noncomputable def gnsVector (f : B →ₚ[ℂ] ℂ) : f.GNS :=
  (f.toPreGNS 1 : f.GNS)

/-- The canonical GNS vector is the class of the unit. -/
theorem gnsVector_def (f : B →ₚ[ℂ] ℂ) : f.gnsVector = (f.toPreGNS 1 : f.GNS) := (rfl)

/-- Acting on the canonical GNS vector produces the class of the acting element. -/
@[simp]
theorem gnsNonUnitalStarAlgHom_apply_gnsVector (f : B →ₚ[ℂ] ℂ) (a : B) :
    f.gnsNonUnitalStarAlgHom a f.gnsVector = (f.toPreGNS a : f.GNS) := by
  simp [gnsVector_def]

/-- Pairing the canonical GNS vector with the class of `a` recovers the functional at `a`.
Together with the action formula, this identifies the functional with its GNS vector state. -/
@[simp]
theorem inner_gnsVector_coe (f : B →ₚ[ℂ] ℂ) (a : B) :
    inner ℂ f.gnsVector (f.toPreGNS a : f.GNS) = f a := by
  simp [gnsVector_def, preGNS_inner_def]

/-- The squared norm of the canonical GNS vector is the mass of the functional. -/
theorem norm_gnsVector_sq (f : B →ₚ[ℂ] ℂ) : (‖f.gnsVector‖ ^ 2 : ℂ) = f 1 := by
  simp [gnsVector_def, preGNS_norm_sq]

/-- A normalized positive functional has a unit canonical GNS vector. -/
theorem norm_gnsVector (f : B →ₚ[ℂ] ℂ) (hf : f 1 = 1) : ‖f.gnsVector‖ = 1 := by
  have h := f.norm_gnsVector_sq
  rw [hf, ← Complex.ofReal_pow, Complex.ofReal_eq_one] at h
  nlinarith [norm_nonneg f.gnsVector]

end Unital

end PositiveLinearMap
