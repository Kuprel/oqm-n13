/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors

Vendored from Tau Ceti, revision d91980bdc255e6e50506be147ad9bcb88eb9fcc0:
  TauCeti/Analysis/InnerProductSpace/HilbertSum.lean
Only the declaration needed by `OQP34.PaperLib.ApproxSubsetCommuting` is kept
(`lp.adjoint_mapCLM`), with its statement, proof and docstring unchanged.
The Tau Ceti imports (`TauCeti.Analysis.Normed.Lp.MapCLM`, `TauCeti.Analysis.Normed.Lp.Reindex`)
are replaced by `Mathlib.Analysis.Normed.Lp.lpHolder`, where `lp.mapCLM` and its coordinate
`simp` lemma `lp.coe_mapCLM_apply` live in Mathlib v4.38.0-rc2. The module docstring and this note
are new. Reason for vendoring: with this excerpt the project uses Tau Ceti only for real algebraic
geometry. The excerpt compiles with Mathlib v4.38.0-rc2.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpHolder

/-!
# Adjoints of direct sums of operators on Hilbert sums (vendored excerpt)

For Hilbert spaces `E i`, the space `lp E 2` is their Hilbert direct sum. A uniformly bounded family
`T i : E i →L[𝕜] F i` has the direct sum `lp.mapCLM 2 T hK hTK : lp E 2 →L[𝕜] lp F 2` (Mathlib).
This file proves that the adjoint of a direct sum is the direct sum of the adjoints.
-/

public section

open scoped ENNReal InnerProduct InnerProductSpace lp

namespace lp

variable {ι 𝕜 : Type*} [RCLike 𝕜] {E F : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace 𝕜 (E i)] [∀ i, CompleteSpace (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace 𝕜 (F i)] [∀ i, CompleteSpace (F i)]

/-- **Adjoint of a direct sum.** The adjoint of the direct sum `⊕ T i` on the Hilbert sums is the
direct sum of the adjoints, `(⊕ T i)† = ⊕ (T i)†`. -/
theorem adjoint_mapCLM (T : ∀ i, E i →L[𝕜] F i) {K L : ℝ} (hK : 0 ≤ K)
    (hTK : ∀ i, ‖T i‖ ≤ K) (hL : 0 ≤ L) (hTL : ∀ i, ‖(T i)†‖ ≤ L) :
    (mapCLM 2 T hK hTK)† = mapCLM 2 (fun i ↦ (T i)†) hL hTL := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y ↦ ?_).symm
  simp [lp.inner_eq_tsum, ContinuousLinearMap.adjoint_inner_left]

end lp
