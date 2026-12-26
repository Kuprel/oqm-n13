# Quantum correlations with three binary or two ternary measurements are not semialgebraic

This file is the written proof. Theorems A, B and C and every lemma in their proofs are also proved
in Lean 4 (v4.38.0-rc2), and the Lean kernel has checked the proofs; the section "The Lean proof"
says where each step is. What the text quotes as known from earlier work is not part of the Lean
proof. The written proof was produced with an AI system (Claude). AI referees read a draft of the
argument, and an AI audit compared this file with the Lean. No human has read it yet.

## Statement

Parties each choose one of their settings and each get one of their outcomes. A table gives the
joint probabilities of the outcomes for every choice of settings. For two parties it is written
`p(a,b|x,y)`: Alice has setting `x` and outcome `a`, Bob has setting `y` and outcome `b`.

* `C_q`: tables of finite-dimensional tensor-product strategies (projective measurements on
  `ℂ^dA` and `ℂ^dB`, a unit vector in `ℂ^dA ⊗ ℂ^dB`).
* `C_qa`: the closure of `C_q`.
* `C_qc`: tables of commuting-operator strategies: one Hilbert space of any dimension, projective
  measurements `E x a` of Alice and `F y b` of Bob with every `E x a` commuting with every
  `F y b`, and a unit vector `ψ`; `p(a,b|x,y) = <ψ, E x a F y b ψ>`.

`C_q ⊆ C_qa ⊆ C_qc`. A set of tables is semialgebraic if it is a finite Boolean combination of
sets given by polynomial equations and inequalities in the entries.

Open Quantum Problem 34 of the IQOQI Vienna list asks whether `C_qa` is semialgebraic. Known
before: yes when every party has two settings and two outcomes (B. S. Cirel'son, Lett. Math. Phys.
4, 93–100, 1980, for two parties; Ll. Masanes, arXiv:quant-ph/0512100, for any number); no for two
parties with at least 4 settings and 2 outcomes each (Gao, Ji and Liu, arXiv:2609.18865); no when
two of the parties have at least 3 settings and 3 outcomes each (Z. Blore, Lean proof in the
repository zblore/oqp34-lean). Google DeepMind's formal-conjectures lists two further cases as
open, for two parties: 3 settings with 2 outcomes each, and 2 settings with 3 outcomes each.

**Theorem A.** For two parties with 2 settings and 3 outcomes each, no set `C` of tables with
`C_q ⊆ C ⊆ C_qc` is semialgebraic.

**Theorem B.** For two parties with 3 settings and 2 outcomes each, no set `C` of tables with
`C_q ⊆ C ⊆ C_qc` is semialgebraic.

**Theorem C.** Take any number of parties, each with a nonempty finite set of settings and a
nonempty finite set of outcomes. Suppose two of the parties each have at least 3 settings and at
least 2 outcomes, or two of the parties each have at least 2 settings and at least 3 outcomes.
Then no set `C` of tables with `C_q ⊆ C ⊆ C_qc` is semialgebraic.

In particular `C_q`, `C_qa` and `C_qc` are not semialgebraic in these scenarios. The scenarios of
the two earlier negative results are among those of Theorem C. For two parties with the same
number `s` of settings and the same number `k` of outcomes this settles whether `C_qa` is
semialgebraic in the sense defined above: it is exactly when `s ≤ 2` and `k ≤ 2`, or `s = 1`, or
`k = 1`. The positive half is not proved here: the case `s = k = 2` is the cited result, with one
setting the set is the simplex of all probability tables, and with one outcome it is a point. The
problem page asks for a finite list of inequalities `f ≥ 0`. A set given by such a list is
semialgebraic, so the negative answers hold for that form too.

Theorem C says nothing about a scenario in which no two parties satisfy its hypothesis. Some of
these scenarios are settled, for example two settings and two outcomes for every party, where the
answer is yes. For others we know of no answer. An example is two parties where Alice has 3
settings with 2 outcomes and Bob has 2 settings with 3 outcomes.

The problem is posed for general measurements and density operators. They give the same closure
by standard arguments (dilation of the measurements, purification of the state), which are not
part of this proof.

## The idea

The earlier proofs test tables that are synchronous at every setting: equal settings never give
unequal outcomes. Synchrony turns Bob's operators into copies of Alice's, so Alice's operators
alone must satisfy an operator relation whose scalar takes infinitely many values, all of them
rational: four projections with scalar sum (Gao, Ji and Liu), or three operators with spectrum in
`{0,1,2}` and scalar sum (Blore). With three binary or two ternary measurements Alice does not have
enough operators for either relation. With three binary measurements the tables that are
synchronous at every setting even form a semialgebraic set (a theorem of Russell, proved in Lean
in the formalization of Gao, Ji and Liu), so that test cannot work there.

Here synchrony is asked only at some pairs of settings, and one measurement of Bob that is not
synchronised supplies the missing operator. On the closed span of the vectors that Bob's
operators make from `ψ`, that measurement gives an operator which is also a combination of
Alice's operators and a scalar, and the old relations appear with one term taken from Bob. (This
operator sends `Wψ` to `W B ψ` for every word `W` in Bob's operators, where `B` is Bob's
operator. It is in general not the restriction of `B` to the span.)

## Lemma S (synchrony at one pair of settings)

In a commuting-operator strategy, if `p(a,b|x0,y0) = 0` for all `a ≠ b`, then
`E x0 a ψ = F y0 a ψ` for every `a`.

Proof. `E x0 a F y0 b` is a projection, because it is a product of commuting projections. So
`‖E x0 a F y0 b ψ‖² = <ψ, E x0 a F y0 b ψ> = p(a,b|x0,y0) = 0` for `a ≠ b`. Hence
`E x0 a ψ = E x0 a (Σ_b F y0 b) ψ = E x0 a F y0 a ψ`, and in the same way
`F y0 a ψ = (Σ_a' E x0 a') F y0 a ψ = E x0 a F y0 a ψ`. ∎

## Proof of Theorem A (2 settings, 3 outcomes)

The outcomes are `0, 1, 2`, and `wt(a) = a`. Put `A_x = Σ_a wt(a) E x a` and
`B_y = Σ_b wt(b) F y b`. These operators are self-adjoint and satisfy `X(X−1)(X−2) = 0`.

**The test.** Condition (S): `p(a,b|0,0) = 0` for `a ≠ b` (six linear equations). For a table
`p` and a real number `γ` let

    m1(p) = Σ_{a,b} wt(a) p(a,b|0,0) + Σ_{a,b} wt(a) p(a,b|1,0) + Σ_{a,b} wt(b) p(a,b|0,1)
    m2(p) = Σ_{a,b} wt(a)² p(a,b|0,0) + Σ_{a,b} wt(a)² p(a,b|1,0) + Σ_{a,b} wt(b)² p(a,b|0,1)
            + 2 Σ_{a,b} wt(a) wt(b) [ p(a,b|1,0) + p(a,b|0,1) + p(a,b|1,1) ]
    F(p,γ) = m2(p) − 2γ m1(p) + γ²

(in `p(a,b|1,0)` Alice has setting 1 and Bob has setting 0). `F` is a polynomial in the entries
of `p` and in `γ`. Let `Γ(C)` be the set of real `γ` for which some `p ∈ C` satisfies (S) and
`F(p,γ) = 0`.

**Lemma V.** In a commuting-operator strategy with (S), `F(p,γ) = ‖(A_0 + A_1 + B_1 − γ)ψ‖²`.

Proof. Write `S = A_0 + A_1 + B_1`. Then `‖(S−γ)ψ‖² = <S²> − 2γ<S> + γ²`, because `S` is
self-adjoint, `γ` is real and `‖ψ‖ = 1` (`<X>` stands for `<ψ, Xψ>`). First moments:
`<E x a> = Σ_b p(a,b|x,0)` and `<F 1 b> = Σ_a p(a,b|0,1)`, because each measurement sums to 1. So
`<S> = m1`. Squares: `<A_x²> = Σ_a wt(a)² <E x a>` and `<B_1²> = Σ_b wt(b)² <F 1 b>`. Cross terms:
`<A_x B_1> = Σ wt(a) wt(b) p(a,b|x,1)` for `x = 0, 1`. By Lemma S, `A_0 ψ = B_0 ψ`, so
`Re<ψ, A_0 A_1 ψ> = Re<A_0 ψ, A_1 ψ> = Re<B_0 ψ, A_1 ψ> = Σ wt(a) wt(b) p(a,b|1,0)`. So
`<S²> = m2`. ∎

**Lemma E.** If `γ ∈ Γ(C_qc)`, there are a nonzero Hilbert space `M` and self-adjoint operators
`T_0, T_1, T_2` on `M` with `T_i(T_i−1)(T_i−2) = 0` and `T_0 + T_1 + T_2 = γ`.

Proof. By Lemma V, `(A_0 + A_1 + B_1)ψ = γψ`. Let `M_0` be the span of the vectors `Wψ`, where `W`
is a finite product of Bob's projections (the empty product included), and let `M` be its
closure. `ψ ∈ M`, so `M ≠ 0`. Every `W` commutes with `A_0` and `A_1`. For such `W`,

    A_0 Wψ = W A_0 ψ = W B_0 ψ,        A_1 Wψ = W(γ − A_0 − B_1)ψ = γWψ − W B_0 ψ − W B_1 ψ,

and `W B_y ψ` is a combination of vectors `W'ψ`. So `M_0` is invariant under `A_0` and `A_1`, and
`M` is too, because these operators are continuous. Put `T = γ − A_0 − A_1` on the whole space.
`T` is self-adjoint, leaves `M` invariant, and commutes with every `W`, `W B_1` and `W B_1²`,
since these commute with `A_0` and `A_1`. Since `Tψ = B_1ψ`, we get `T(Rψ) = R B_1 ψ` for
`R = W, W B_1, W B_1²`. So `T^k Wψ = W B_1^k ψ` for `k = 1, 2, 3` and

    T(T−1)(T−2) Wψ = W B_1(B_1−1)(B_1−2) ψ = 0.

The kernel of the bounded operator `T(T−1)(T−2)` is closed and contains `M_0`, hence `M`. Take
`T_0 = A_0|M`, `T_1 = A_1|M` and `T_2 = T|M`. Their sum is `γ` by the definition of `T`. ∎

`T_2` is not the restriction of `B_1` to `M`. It is the operator `Wψ ↦ W B_1 ψ`.

**Lemma Q (classical; Lean proof by Blore).** If three self-adjoint operators with
`X(X−1)(X−2) = 0` on a nonzero Hilbert space sum to `γ`, then `γ` is rational. So `Γ(C_qc) ⊆ ℚ`.
Blore's written proof credits the two functors behind this lemma, and the list of possible `γ`, to
the Kiev school (Kruglyak, Rabanovich and Samoilenko; Mellit, Rabanovich and Samoilenko;
Ostrovskyi; Ostrovskyi and Samoilenko).

**Lemma R.** `3 − 1/m ∈ Γ(C_q)` for every `m ≥ 1`.

Proof. Blore's ladder gives, for each `m ≥ 1`, three such operators `T_0, T_1, T_2` with sum
`3 − 1/m` on some `ℂ^n`, `n ≥ 1`. Let `Φ = n^{-1/2} Σ_i e_i ⊗ e_i`. Alice measures the spectral
projections of `T_0` (setting 0) and of `T_1` (setting 1) on the first factor. Bob measures, on
the second factor, the entrywise complex conjugates of the spectral projections of `T_0`
(setting 0) and of `T_2` (setting 1). For self-adjoint `P`, `(1 ⊗ conj P)Φ = (P ⊗ 1)Φ`. So (S)
holds, and `(A_0 + A_1 + B_1 − γ)Φ = ((T_0 + T_1 + T_2 − γ) ⊗ 1)Φ = 0`, so `F = 0` by Lemma V. ∎

**End of the proof.** Let `C` be semialgebraic with `C_q ⊆ C ⊆ C_qc`. The set of pairs `(γ,p)`
with `p ∈ C`, (S) and `F(p,γ) = 0` is semialgebraic. Its projection to the `γ`-axis is `Γ(C)`,
which is semialgebraic by the Tarski–Seidenberg theorem, so it is a finite union of points and
open intervals. `Γ(C) ⊆ Γ(C_qc) ⊆ ℚ` contains no interval, so `Γ(C)` is finite. But
`Γ(C) ⊇ Γ(C_q)` contains `3 − 1/m` for all `m ≥ 1`. ∎

## Proof of Theorem B (3 settings, 2 outcomes)

The outcomes are `0, 1`. Put `P_x = E x 1` and `Q_y = F y 1`.

**The test.** Conditions (S0): `p(a,b|0,0) = 0` for `a ≠ b`, and (S1): `p(a,b|1,1) = 0` for
`a ≠ b`. Let

    m1(p) = Σ_b p(1,b|0,0) + Σ_b p(1,b|1,0) + Σ_b p(1,b|2,0) + Σ_a p(a,1|0,2)
    m2(p) = m1(p) + 2 [ p(1,1|1,0) + p(1,1|2,0) + p(1,1|2,1) + p(1,1|0,2) + p(1,1|1,2) + p(1,1|2,2) ]
    G(p,γ) = m2(p) − 2γ m1(p) + γ²

and let `Γ(C)` be the set of `γ` for which some `p ∈ C` satisfies (S0), (S1) and `G(p,γ) = 0`.

**Lemma V'.** In a commuting-operator strategy with (S0) and (S1),
`G(p,γ) = ‖(P_0 + P_1 + P_2 + Q_2 − γ)ψ‖²`.

Proof. As for Lemma V, with `<X²> = <X>` for a projection `X`. By Lemma S, `P_0 ψ = Q_0 ψ` and
`P_1 ψ = Q_1 ψ`. So `Re<P_0 P_1> = Re<Q_0 ψ, P_1 ψ> = p(1,1|1,0)` and `Re<P_0 P_2> = p(1,1|2,0)`
(both use (S0)), `Re<P_1 P_2> = Re<Q_1 ψ, P_2 ψ> = p(1,1|2,1)` (uses (S1)), and
`<P_x Q_2> = p(1,1|x,2)`. ∎

**Lemma E'.** If `γ ∈ Γ(C_qc)`, there are a nonzero Hilbert space `M` and four orthogonal
projections on `M` with sum `γ`.

Proof. By Lemma V', `(P_0 + P_1 + P_2 + Q_2)ψ = γψ`. Let `M` be the closed span of the vectors `Wψ`,
where `W` is a finite product of Bob's projections at all three settings (the empty product
included); `ψ ∈ M`, so `M ≠ 0`. For such `W`:

    P_0 Wψ = W Q_0 ψ,   P_1 Wψ = W Q_1 ψ,   P_2 Wψ = W(γ − P_0 − P_1 − Q_2)ψ = W(γ − Q_0 − Q_1 − Q_2)ψ.

The first two equations use `P_0 ψ = Q_0 ψ` and `P_1 ψ = Q_1 ψ` (Lemma S); the third uses both and
the eigenvector equation. So `M` is invariant under `P_0`, `P_1` and `P_2`.
Put `T = γ − P_0 − P_1 − P_2`. It commutes with every `W`, and `Tψ = Q_2 ψ`. So `T(Wψ) = W Q_2 ψ`
and `T²(Wψ) = T(W Q_2 ψ) = W Q_2 Q_2 ψ = T(Wψ)`. The kernel of `T² − T` is closed and contains
every `Wψ`, so `T|M` is a self-adjoint idempotent. The four projections are `P_0|M`, `P_1|M`,
`P_2|M` and `T|M`. ∎

**Lemma Q' (Kruglyak, Rabanovich and Samoilenko, "On sums of projections", Funct. Anal. Appl. 36
(2002) 182–195).** If four orthogonal projections (self-adjoint idempotents; they need not
commute) on a nonzero Hilbert space sum to `γ`, then
`γ ∈ {0,1,2,3,4} ∪ {2 − 2/m, 2 + 2/m : m ≥ 3}`. In particular `γ` is rational. So `Γ(C_qc) ⊆ ℚ`.

**Lemma R'.** `2 − 2/m ∈ Γ(C_q)` for every `m ≥ 3`.

Proof. There are four real symmetric idempotent `m × m` matrices `R_0, …, R_3` with sum
`2 − 2/m`. The state is `Φ` as above. Alice's measurement at setting `x` is `{1 − R_x, R_x}` for
`x = 0, 1, 2`. Bob's measurements are `{1 − R, R}` with `R = R_0, R_1, R_3`.
`(1 ⊗ R)Φ = (R ⊗ 1)Φ` for real symmetric `R`, so (S0) and (S1) hold, and
`(P_0 + P_1 + P_2 + Q_2 − γ)Φ = ((R_0 + R_1 + R_2 + R_3 − γ) ⊗ 1)Φ = 0`. ∎

**End of the proof.** As for Theorem A, with the numbers `2 − 2/m`, `m ≥ 3`. ∎

## Proof of Theorem C (larger scenarios, more parties)

**Two parties, larger alphabets.** Let the small scenario have settings `X₀`, `Y₀` and outcomes
`A₀`, `B₀`, all nonempty, and the large one `X`, `Y`, `A`, `B`, each set at least as large. Choose
injections `j_X : X₀ → X`, `j_Y : Y₀ → Y`, `k_A : A₀ → A`, `k_B : B₀ → B` and left inverses `σ_X`,
`σ_Y`, `m_A`, `m_B` (so `σ_X j_X = id`, and so on). Define a map `π` from large tables to small
tables:

    (π p)(a₀, b₀ | x₀, y₀) = Σ_{m_A(a) = a₀, m_B(b) = b₀} p(a, b | j_X x₀, j_Y y₀).

It keeps the settings in the image of the injections and merges outcomes.

1. `π` is linear, so the image of a semialgebraic set under `π` is semialgebraic
   (Tarski–Seidenberg).
2. `π(C_qc) ⊆ C_qc`: in a commuting-operator strategy use the measurements
   `E'(x₀, a₀) = Σ_{m_A(a) = a₀} E(j_X x₀, a)`, and the same for Bob, with the same space and
   vector. Sums of orthogonal projections of one measurement are projections, and they commute
   with Bob's. For one `x₀` the classes `m_A = a₀` partition `A`, so the new projections are
   orthogonal to each other and have sum 1.
3. If `C_q ⊆ C` for the large scenario, then `π(C)` contains the small `C_q`: from a small
   strategy make a large one with `E(x, a) = Σ_{k_A(a₀) = a} E₀(σ_X x, a₀)`, which is `E₀(σ_X x, a₀)`
   if `a = k_A(a₀)` and `0` if `a` is not in the image of `k_A`, and the same for Bob, with the
   same spaces and vector. Its table is in `C_q ⊆ C`, and
   `π` sends it back to the small table, because `σ_X j_X = id` and `m_A k_A = id`.

So a semialgebraic `C` between `C_q` and `C_qc` in the large scenario would give the
semialgebraic set `π(C)` between `C_q` and `C_qc` in the small one. By Theorems A and B there is
no such set for `(2 settings, 3 outcomes)` and for `(3 settings, 2 outcomes)`.

**More parties (Blore).** Rename the parties so that the two parties of the hypothesis are the
first two. Fix one setting for each other party, and map a table to the two-party table of the
first two parties in which the other parties have these settings and their outcomes are summed
over. This map is linear, sends `C_qc` into the two-party `C_qc`, and its image of every set
containing `C_q` contains the two-party `C_q` (give the other parties the space `ℂ` and the
measurement that always answers a fixed outcome). Renaming parties, settings or outcomes keeps
`C_q`, `C_qc` and semialgebraic sets. So the two-party statement gives the statement for all
parties.

For `C_qa` with more than two parties there is an argument that does not use `C_qa ⊆ C_qc` for
that number of parties. The map is continuous and sends `C_q` into the two-party `C_q`, so it sends
`C_qa` to a set between the two-party `C_q` and the two-party `C_qa ⊆ C_qc`. ∎

## The Lean proof

Lean 4 v4.38.0-rc2, Mathlib and Tau Ceti at their tags `v4.38.0-rc2`. The statements are in
`Challenge.lean`, with the definitions of `C_q`, `C_qa`, `C_qc` and of semialgebraic sets of
tables copied from formal-conjectures. Only the axioms `propext`, `Classical.choice` and
`Quot.sound` are used.

| Written proof | Lean |
| --- | --- |
| Theorem A | `OQP34X.not_isSemialgebraic_two_three` (`OQP34X/Two3/Theorem.lean`); in the terms of formal-conjectures: `oqp_34.variants.two_settings_three_outcomes_between`, and for `C_qa`: `oqp_34.variants.two_settings_three_outcomes` |
| Theorem B | `OQP34X.not_isSemialgebraic_three_two` (`OQP34X/Three2/Theorem.lean`); `oqp_34.variants.three_settings_two_outcomes_between`, and for `C_qa`: `oqp_34.variants.three_settings_two_outcomes` |
| Theorem C | `oqp_34.variants.at_least_three_settings`, `oqp_34.variants.at_least_three_outcomes`, and for `C_qa` the two statements with `_closure` (`Solution.lean`); they are `OQP34X.not_isSemialgebraic_multi_pair_three_settings`, `OQP34X.not_isSemialgebraic_multi_pair_three_outcomes` and the two with `_cqa_` in `OQP34X/General.lean` |
| The case of Theorem C with two parties, 4 settings and 2 outcomes each (the result of Gao, Ji and Liu) | `oqp_34.variants.four_binary_settings`, in the words of formal-conjectures |
| Condition (S), `F`, `Γ(C)` | `OQP34X.IsSync00`, `OQP34X.witnessF23`, `OQP34X.gammaSet23` (`OQP34X/Two3/Witness.lean`) |
| Lemma V | `OQP34X.norm_sq_eq_witnessF23` (`OQP34X/Two3/Extraction.lean`) |
| Lemma E | `OQP34X.exists_gammaTriple_of_mem_gammaSet23_cqc` |
| Lemma Q | `OQP34.IsGammaTriple.rational` (`OQP34/Rationality.lean`), used in `OQP34X.gammaSet23_cqc_rational` |
| Lemma R | `OQP34X.ladder_mem_gammaSet23_cq` (`OQP34X/Two3/Realisation.lean`), from `OQP34.finFamilyExists_ladder` |
| End of the proof of A | `OQP34X.gammaSet23_finite` (`OQP34X/Two3/Witness.lean`) |
| Conditions (S0), (S1), `G`, `Γ(C)` | `OQP34X.IsSync0011`, `OQP34X.witnessF32`, `OQP34X.gammaSet32` (`OQP34X/Three2/Witness.lean`) |
| Lemma S | `OQP34X.Three2.proj_apply_eq_of_sync` (`OQP34X/Three2/Extraction.lean`); for Theorem A it is proved inside `OQP34X.exists_gammaTriple_of_mem_gammaSet23_cqc`. The Lean statement of Lemma V' takes its conclusion as a hypothesis, and that of Lemma V a consequence of it |
| Lemma V' | `OQP34X.norm_sq_eq_witnessF32` (`OQP34X/Three2/Extraction.lean`) |
| Lemma E' | `OQP34X.exists_four_projections_of_mem_gammaSet32_cqc` |
| Lemma Q' | `OQP34X.mem_krsParameterSet_of_sum_four_projections`, `OQP34X.four_projections_sum_rational` (`OQP34X/Three2/FourProjections.lean`), used in `OQP34X.gammaSet32_cqc_rational` |
| Lemma R' | `OQP34X.discrete_mem_gammaSet32_cq` (`OQP34X/Three2/Realisation.lean`), from `OQP34X.exists_four_real_projections` |
| End of the proof of B | `OQP34X.gammaSet32_finite` (`OQP34X/Three2/Witness.lean`) |
| Theorem C, two parties | `OQP34X.not_isSemialgebraic_of_base` (`OQP34X/General.lean`), with `OQP34.pushCorr` and `OQP34.pushPVM` (`OQP34/MoreSettings.lean`) |
| Theorem C, more parties | `OQP34X.not_isSemialgebraic_multi_pair_of_base`, with `OQP34.dropParties` and `OQP34.relabel` (`OQP34/MoreParties.lean`) |
| `C_qa ⊆ C_qc` | `CStarAlgebra.approxTensorCorrelations_subset_commutingOperatorCorrelations` (`OQP34/PaperLib/ApproxSubsetCommuting.lean`) |

Three differences between the Lean and the text above. In Lean the realisation of Lemma R' does not
use that the four projections are real: Bob measures their entrywise complex conjugates, as in
Lemma R. The Lean statement of Lemma E' produces the four projections as a family indexed by
`Fin 4`. And for more than two parties the Lean does not prove `C_qa ⊆ C_qc`: the map in the proof
of Theorem C sends `C_q` into the two-party `C_q` (`OQP34.image_dropParties_cq_subset`), so by
continuity it sends `C_qa` into the two-party `C_qa`, which lies in the two-party `C_qc`
(`OQP34.image_dropParties_cqa_subset`). The two Lean statements with `_closure` are for sets of
settings and outcomes in `Type`.

## What is used from earlier work

* M. Gao, Z. Ji and C. Liu, arXiv:2609.18865, and its Lean formalization in
  google-deepmind/formal-papers-2026: the shape of the argument (a test polynomial on synchronous
  tables, the closed span of the vectors made by Bob's operators, projection to the `γ`-axis), and
  the Lean proof of the classification of four projections with scalar sum (a theorem of Kruglyak,
  Rabanovich and Samoilenko) with the explicit matrices.
* Z. Blore, repository zblore/oqp34-lean (Apache-2.0), registered as PALOMAR-2026-12-21-000059,
  which follows the method of Gao, Ji and Liu: the Lean proofs of the rationality lemma and of the
  ladder for three operators with spectrum in `{0,1,2}` (classical results, see Lemma Q), the
  realisation with the maximally entangled state, the passage to larger alphabets and to more
  parties, and the reduction from the formal statement to two-party tables. The Lean library here
  is a port of that library to Lean 4.38.0-rc2 plus the new files.
* PaperLib (repository google-deepmind/formal-papers, tag v4.36.0): the two-party definitions of
  `C_q`, `C_qa` and `C_qc` and the proof of `C_qa ⊆ C_qc`, copied in Blore's library.
* The Tau Ceti library: semialgebraic sets and the Tarski–Seidenberg theorem. Two files of an older
  revision of it (GNS construction, Hilbert sums) are copied into `OQP34X/Vendor`.

New here: the use of synchrony at only some pairs of settings, the two test polynomials, and
Lemmas E and E', where a measurement of Bob that is not synchronised becomes an operator on the
closed span.

## Checks

* Lean: every file but `Challenge.lean` compiles with warnings treated as errors, and
  `Challenge.lean` warns only for its nine `sorry`; the nine statements depend only on
  the axioms `propext`, `Classical.choice` and `Quot.sound`; the statements and every definition
  they use agree between `Challenge.lean` and the solution; the definitions are character for
  character those of formal-conjectures at commit `15bd5c6`; the proofs were replayed with the
  Lean kernel (`leanchecker`) and with a second kernel (`con-ron`).
* Numerics, before the Lean proof existed: the realisations are valid strategies with the
  required zeros and `F = 0`, `G = 0` to `1e-14`; Lemmas V and V' hold on random strategies that
  satisfy the conditions and fail when a condition or an index is changed; Lemmas E and E' hold on
  examples where `M` is a proper subspace and the extra operator differs from Bob's operator
  restricted to `M`.
* Searches of published and public sources on 2026-12-25 found no earlier answer for 3 settings
  with 2 outcomes or for 2 settings with 3 outcomes. Two public lists gave these cases as open:
  formal-conjectures (the file of problem 34), and the catalogue
  jpbruneton/open_quantum_problems (entry N13, review of 22 December 2026: three binary settings,
  and two settings with three or more outcomes). This is a search result. No one working in the
  field has yet confirmed that the two cases were open or read this proof.
