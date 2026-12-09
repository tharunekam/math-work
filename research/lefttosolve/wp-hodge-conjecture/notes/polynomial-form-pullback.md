# R2.H1 / Stokes: polynomial substitution instead of currying

Paper argument and staged source only; no new accepted declaration. Parent 286d186abdc5fad39e9a2db35110cf129d35705b.

The raw Stokes job 146316282134 (run 47723481481) rejected the old currying implementation in W863PullbackRegularity at line 37. The current root has an explicit continuous-linear coercion repair; it has not yet been rechecked. Instead of a second arity induction, use the existing bundled polynomial substitution in the pinned Mathlib.

For finite slot set I write M_F = continuous multilinear maps from F^I to G, and M_E analogously. The map

    P : (E →L F)^I → (M_F →L M_E)
    P(T)(a)(v) = a(i ↦ T_i(v_i))

is itself a continuous multilinear map, with ||P(T)|| ≤ ∏ ||T_i||. It is therefore C^r for every r (including zero arity and analytic regularity). If a and T vary C^r on a parameter set U, then P(T(x))(a(x)) is C^r on U by continuous bilinear evaluation. For the differential-form pullback, use the same T in every slot. This handles the entire form coefficient in its multilinear presentation, rather than just its scalar coefficients.

To recover the alternating presentation, the forgetful inclusion admits a bounded linear left inverse over ℝ for every finite I: normalized antisymmetrization

    R(m)(v) = (1/|I|!) ∑_{σ ∈ Sym(I)} sign(σ) m(v ∘ σ).

Swapping two inputs pairs terms by the corresponding transposition, giving the sign law; if two inputs coincide the sum is its own negative, hence zero. Each reindexing is an operator-norm isometry. The triangle inequality and the count |I|! give ||R(m)|| ≤ ||m||, including I empty. On alternating m the sign rule makes every signed summand equal m, so R is a left inverse. Equivalently in the registered finite-dimensional spaces, a linear left inverse of the injective forgetful map is continuous by finite-dimensionality. Neither construction needs differentiability of a variable inverse. The new staged alternating theorem takes R and its left-inverse identity as explicit hypotheses; the actual bundled normalized projection is not yet formalized.

On an open local inverse neighborhood V, let H be the smooth ambient inverse extension, β the intrinsic chart form on U, and require H(V) ⊆ U after shrinking V. Then A(y)=β(H(y)) is C∞ on V by composition, and T(y)=DH_y is C∞ on V by derivative regularity (only open V and local smoothness are needed). Polynomial substitution plus R gives C∞ on V of the actual form-valued map. The inverse germ pullback lemma at the preceding checkpoint then gives all active chart identities. This supplies the missing regularity route for the simultaneous affine selection, conditional on the actual recovery construction and local inverse adapters. For the separate Stokes result the same substitution handles C¹ coefficient regularity of pullbacks by C² parametrizations. FacetEvaluation still has its own independent errors.

Pinned Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474 directly inspected:
- Mathlib/Analysis/Normed/Module/Multilinear/Basic.lean:1055–1058 and 1095–1132 (norm bound and compContinuousLinearMapContinuousMultilinear)
- Mathlib/Analysis/Calculus/ContDiff/CPolynomial.lean:53–64 (ContinuousMultilinearMap.contDiff)
- Mathlib/Analysis/Calculus/ContDiff/Operations.lean:100–125 (contDiffOn_pi)
- Mathlib/Analysis/Calculus/ContDiff/Comp.lean:452–507 (composition on sets and clm_apply)
- Mathlib/Topology/Algebra/Module/Alternating/Topology.lean:175 (toContinuousMultilinearMapCLM)
- Mathlib/LinearAlgebra/Alternating/Basic.lean:835–866 (algebraic alternatization)

No active checker inputs changed. The staged proof uses definitional equality between slotwise and alternating composition, itself subject to kernel replay. The harmonic representative, de Rham pairing, support and divisor realization obligations remain.
