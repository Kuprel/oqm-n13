# Quantum correlations with three binary or two ternary measurements are not semialgebraic

Parties share an entangled state. Each party chooses one of its settings and gets one of its
outcomes. The joint probabilities `p(a | x)` of the outcomes `a` for the settings `x` form a table.
`Cq` is the set of tables of finite-dimensional tensor-product strategies, `Cqa` is its closure, and
`Cqc` is the set of tables of commuting-operator strategies.

[Open Quantum Problem 34](https://oqp.iqoqi.oeaw.ac.at/the-geometry-of-quantum-nonlocality/) of the
IQOQI Vienna list asks whether `Cqa` is semialgebraic in every scenario, that is, whether a finite
Boolean combination of polynomial equations and inequalities describes it. It is for two settings
and two outcomes per party (Tsirelson, Masanes). It is not when two parties have at least 4
settings and 2 outcomes each ([Gao, Ji and Liu](https://arxiv.org/abs/2609.18865)) or at least 3
settings and 3 outcomes each ([Z. Blore](https://github.com/zblore/oqp34-lean), Lean proof).

This project proves in Lean 4 that the answer is also no for two parties with 3 settings and 2
outcomes each, or with 2 settings and 3 outcomes each, and in every larger scenario. All theorems
are in the namespace `OpenQuantumProblem34`.

| Theorem | Meaning |
| --- | --- |
| `oqp_34.variants.three_settings_two_outcomes_between` | Two parties with 3 settings and 2 outcomes each: no set `C` of tables with `Cq ⊆ C ⊆ Cqc` is semialgebraic. |
| `oqp_34.variants.three_settings_two_outcomes` | In that scenario `Cqa` is not semialgebraic. |
| `oqp_34.variants.two_settings_three_outcomes_between` | Two parties with 2 settings and 3 outcomes each: no set `C` of tables with `Cq ⊆ C ⊆ Cqc` is semialgebraic. |
| `oqp_34.variants.two_settings_three_outcomes` | In that scenario `Cqa` is not semialgebraic. |
| `oqp_34.variants.at_least_three_settings` | Any number of parties, at least two. If two of them have at least 3 settings and at least 2 outcomes each, no set `C` with `Cq ⊆ C ⊆ Cqc` is semialgebraic. |
| `oqp_34.variants.at_least_three_settings_closure` | In those scenarios `Cqa` is not semialgebraic. |
| `oqp_34.variants.at_least_three_outcomes` | Any number of parties, at least two. If two of them have at least 2 settings and at least 3 outcomes each, no set `C` with `Cq ⊆ C ⊆ Cqc` is semialgebraic. |
| `oqp_34.variants.at_least_three_outcomes_closure` | In those scenarios `Cqa` is not semialgebraic. |
| `oqp_34.variants.four_binary_settings` | Two parties with 4 settings and 2 outcomes each: no set `C` with `Cq ⊆ C ⊆ Cqc` is semialgebraic. This is the result of Gao, Ji and Liu as formal-conjectures states it. Here it is a case of `oqp_34.variants.at_least_three_settings`. |

With the known answer for two settings and two outcomes, this settles the question for two parties
that have the same number of settings and the same number of outcomes: `Cqa` is semialgebraic
exactly when there are at most two settings and at most two outcomes, or only one setting, or only
one outcome. The positive half is not formalised here: two settings and two outcomes is the cited
result, and with one setting or one outcome the set is a polytope. The problem page asks for a
finite list of polynomial inequalities. A set given by such a list is semialgebraic, so the
negative answers hold for that form too.

## Relation to formal-conjectures

The definitions are copied, unchanged, from
[OpenQuantumProblems/34.lean](https://github.com/google-deepmind/formal-conjectures/blob/15bd5c6c7ce128f62e04c2862108ca4358e4c0e3/FormalConjectures/OpenQuantumProblems/34.lean)
in Google DeepMind's formal-conjectures repository, together with the definition of a semialgebraic
set that the file uses. At that commit the file marks two statements as open questions and says that
no answer is known:

```
oqp_34.variants.three_settings_two_outcomes :
    IsSemialgebraicTables (Cqa (fun _ : Fin 2 => Fin 3) (fun _ : Fin 2 => Fin 2))
oqp_34.variants.two_settings_three_outcomes :
    IsSemialgebraicTables (Cqa (fun _ : Fin 2 => Fin 2) (fun _ : Fin 2 => Fin 3))
```

The answer to both is no. The theorems of these two names here state the negation,
`¬ IsSemialgebraicTables (Cqa ..)`. The statement `oqp_34.variants.four_binary_settings` is copied
from that file, where it is marked solved and has no Lean proof with these definitions. The other
six statements are not in that file; four of them are adapted from its `many_parties` statements.

formal-conjectures at that commit uses Lean 4.36.0 and Mathlib v4.36.0. Here the same text is
compiled with Lean 4.38.0-rc2 and Mathlib v4.38.0-rc2. The theorems were not compiled with the
versions of formal-conjectures.

Two files hold the copied definitions: `Challenge.lean`, with the statements and no proofs, and
`OQP34X/Statement.lean`, which `Solution.lean` imports.

## The proof

`PROOF.md` is the written proof: Theorems A and B for the two base scenarios, and Theorem C for
larger scenarios and more parties. The idea is this.

The earlier proofs test tables that are synchronous at every setting. Synchrony turns Bob's
operators into copies of Alice's. So Alice's operators alone must satisfy an operator relation whose
scalar takes infinitely many values, all of them rational: four projections whose sum is a scalar
(Gao, Ji and Liu), or three operators with spectrum in `{0, 1, 2}` whose sum is a scalar (Blore).
With three binary or two ternary measurements Alice does not have enough operators. With three
binary measurements the tables that are synchronous at every setting even form a semialgebraic set
(a theorem of Russell, proved in Lean in the formalization of Gao, Ji and Liu), so that test cannot
work there. Here synchrony is asked at some pairs of settings only, and one measurement of Bob that
is not synchronised supplies the missing operator. On the closed span of the vectors that Bob's
operators produce from the state, that measurement acts as an operator built from Alice's, and the
old relations appear with one term taken from Bob.

The steps, for 2 settings and 3 outcomes (`OQP34X/Two3/`) and for 3 settings and 2 outcomes
(`OQP34X/Three2/`):

1. `Witness.lean`: a polynomial `F(p, γ)` in the entries of a table `p` and a real number `γ`. For a
   commuting-operator strategy whose table is synchronous at the chosen pairs of settings,
   `F(p, γ) = ‖(S − γ)ψ‖²` (proved in `Extraction.lean`), where `S` is a sum of operators of Alice
   and one operator of Bob.
   `Γ(C)` is the set of `γ` for which some table in `C` is synchronous at those pairs and has
   `F(p, γ) = 0`.
2. `Extraction.lean`: if `γ` is in `Γ(Cqc)`, some nonzero Hilbert space carries three self-adjoint
   operators with spectrum in `{0, 1, 2}` and sum `γ` (first scenario), or four projections with sum
   `γ` (second scenario).
3. Such a `γ` is rational. First scenario: a classical lemma, in Blore's Lean proof,
   `OQP34/Rationality.lean`. Second scenario:
   the list of the possible sums of four projections, a theorem of Kruglyak, Rabanovich and
   Samoilenko, taken in Lean from the formalization of Gao, Ji and Liu
   (`OQP34X/Three2/FourProjections.lean`).
4. `Realisation.lean`: `Γ(Cq)` contains `3 − 1/m` for every `m ≥ 1` (first scenario, a classical
   construction in Blore's Lean proof) or `2 − 2/m` for every `m ≥ 3` (second scenario, explicit
   matrices). The strategies use the maximally entangled state.
5. `Theorem.lean`: let `C` be semialgebraic with `Cq ⊆ C ⊆ Cqc`. Then `Γ(C)` is semialgebraic by the
   Tarski–Seidenberg theorem, imported from the [Tau Ceti](https://github.com/TauCetiProject/TauCeti)
   library. So it is a finite union of points and intervals. It lies in `ℚ`, so it is finite. But it
   contains infinitely many numbers.
6. `OQP34X/Bridge.lean`, `OQP34X/General.lean`, `Solution.lean`: from the two-party sets of the
   library to the definitions of formal-conjectures, to larger sets of settings and outcomes, and to
   more parties. These steps use Blore's proofs with the two-party theorem as a hypothesis.

The folder `OQP34/` is Blore's library, ported to Lean 4.38.0-rc2. The lemma numbers in its comments
are those of
[his `PROOF.md`](https://github.com/zblore/oqp34-lean/blob/d991cc4e8455b649a28aba074c483db08861b991/PROOF.md). `OQP34X/Vendor/` holds seven
declarations copied from an older revision of Tau Ceti.

## Earlier work used

- **Zayn Blore, [zblore/oqp34-lean](https://github.com/zblore/oqp34-lean)**, commit `d991cc4`,
  Apache-2.0, registered as PALOMAR-2026-12-21-000059. The library is included under `OQP34/`,
  ported from Lean 4.36 to Lean 4.38.0-rc2, with small edits in eight files and one new file split
  off. The new proofs use its Lean proofs of the rationality lemma and of the ladder, its
  realisation with the maximally entangled state and its steps to more settings and parties. Its
  documentation credits the operator theory behind the lemma and the ladder to Kruglyak,
  Rabanovich, Samoilenko, Mellit and Ostrovskyi.
- **Gao, Ji and Liu, arXiv:2609.18865**: the method (a test polynomial on synchronous tables, the
  closed span of the vectors that Bob's operators produce, the Tarski–Seidenberg theorem). Its Lean
  formalization is in
  [google-deepmind/formal-papers-2026](https://github.com/google-deepmind/formal-papers-2026/tree/74af66e0efa81b88015ad1a417c9749fe05e2636/arxiv/2609.18865),
  Apache-2.0, with its attribution notice for the paper, which is under CC BY 4.0. `NOTICE` keeps
  that notice. `OQP34X/Three2/FourProjections.lean` is a cut-down copy of one of its files. Blore's
  library adapts further parts of it, and has four files with declarations from PaperLib
  ([google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers), Apache-2.0).
- **[Tau Ceti](https://github.com/TauCetiProject/TauCeti)**, Apache-2.0: semialgebraic sets and the
  Tarski–Seidenberg theorem, as a dependency.
- **[Mathlib](https://github.com/leanprover-community/mathlib4)**, Apache-2.0, as a dependency.
- **formal-conjectures**, Apache-2.0: the definitions.

`NOTICE` gives the commits, the copied declarations and the changes.

## Limits

- Strategies use projective measurements and unit vectors, as in the formal-conjectures file. The
  problem is posed for general measurements and density operators. The passage between the two is
  standard: dilate the measurements and purify the state (Paulsen, Severini, Stahlke, Todorov and
  Winter, [arXiv:1407.6918](https://arxiv.org/abs/1407.6918), Section 2, discuss it for two
  parties). It is cited here, not formalised.
- The theorems need two parties that both have at least 3 settings and 2 outcomes, or both have at
  least 2 settings and 3 outcomes. Nothing is proved for other scenarios, for example one party with
  3 settings and 2 outcomes and the other with 2 settings and 3 outcomes.
- The proof gives no description of the sets.
- The written proof and all new Lean code were written by an AI (Claude). No human has read them.
  The Lean kernel checks the proofs. `Challenge.lean` holds the definitions and statements to read.
- Ozawa ([arXiv:1212.1700](https://arxiv.org/abs/1212.1700), Section 20) expected, without proof,
  that the two-party sets are not semialgebraic beyond two settings and two outcomes.
- That the result is new rests on two lists and on searches. formal-conjectures lists the two base
  scenarios as open, in the file that Blore contributed with his result. The catalogue
  [jpbruneton/open_quantum_problems](https://github.com/jpbruneton/open_quantum_problems), entry
  N13, in its review of 22 December 2026, leaves open three binary settings, and two settings with
  three or more outcomes. Two searches on 25 December 2026 (arXiv, the papers that cite Gao, Ji and
  Liu, GitHub, Zenodo, MathOverflow, problem lists and proof registries) found no earlier answer.
  MathSciNet, Google Scholar, the Lean Zulip and social media were not searched. No one working in
  the field has confirmed that the result is new.

## Build

Lean 4.38.0-rc2 with Mathlib and Tau Ceti at their tags `v4.38.0-rc2`. In this folder:

```
lake exe cache get
lake build
```

The compared theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

What was run where the proof was made: every module was compiled on its own with `lean`
4.38.0-rc2 and the options that the lakefile sets, with warnings treated as errors (only
`Challenge.lean` warns, for its nine `sorry`). The nine theorems and all they depend on were
replayed in Lean's kernel with `leanchecker`, and every module but `Challenge` in a second kernel,
con-ron. The statements and the constants they use were compared between `Challenge.lean` and
`Solution.lean`. `lake build` and `lake comparator` were not run there.

Licence: Apache-2.0 (`LICENSE`). See also `NOTICE`.
