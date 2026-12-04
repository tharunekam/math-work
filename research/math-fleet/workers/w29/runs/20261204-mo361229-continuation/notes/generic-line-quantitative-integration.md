# Finite-field Lang–Weil integration: exact remaining chain

Status: planning and dependency audit, not a completed Lean theorem. Parent problem MO-361229 remains unsolved.

## Actual monic hypersurface count

Let P ∈ k[t₀,…,tₙ][Y] be monic of Y-degree m. For every finite k-field F, put q = |F| and
N(F) = #{(x,y) ∈ F^(n+1) × F : P(x,y)=0}.
Use parameters c ∈ (F×)^n and a,b ∈ F^n, with graph coordinates
x₀=s and xᵢ₊₁=(aᵢ+bᵢs)/cᵢ.

The parameter count is H=(q−1)^n q^(2n), and every point occurs on exactly
L=(q−1)^n q^n lines, so the accepted incidence pattern gives Σλ Nλ=N(F)L and H/L=q^n.
The graph-line version is verified in run 47407501125; the scaled-line variant is source
blob 45c480d732e10746b0462fcff3907a08845f809a and still needs checking.

Suppose a single nonzero parameter polynomial B over k controls the good lines and put
D=Σ_i degreeOf_i(B). The existing scaled-line candidate applies the pinned multivariate
Schwartz–Zippel theorem to the mixed coordinate sets F×,F,F. All coordinate sets have
size at least q−1. Thus the bad fraction is at most D/(q−1), uniformly over finite
extensions. Fixing c=1 is not justified by a generic nonvanishing polynomial.

For good lines, absolute irreducibility and the plane-curve estimate give
|Nλ−q|≤C√q. For every line, including bad ones, monicity in Y gives Nλ≤m q by counting
at most m roots for each s. Consequently |Nλ−q|≤(m+1)q without any extra assumption m>0.
A q² bad-fiber bound is insufficient for the desired normalized limit.

Summing and dividing by L yields the concrete estimate
|N(F)−q^(n+1)| ≤ C q^n √q + (m+1)D q^(n+1)/(q−1)
                  ≤ C q^n √q + 2(m+1)D q^n,
because q≥2. The normalized error is at most C/√q+2(m+1)D/q.
All constants depend only on the fixed hypersurface and exceptional polynomial.

## Exact outstanding irreducibility input

The good-line polynomial must be the entire generic substitution of P, after clearing
the nonzero denominator coordinates. Producing one absolutely irreducible factor of
that polynomial does not identify all its points and does not prove the upper estimate.
The strengthened generic-line candidate exports that the slope/denominator parameters
are algebraically independent over the original function field and generate L over it
(source blob 2509369348a7c1ddee89f3f1369907e52a396995).

The remaining bridge is an injective map from the whole generic hypersurface quotient
to L, or equivalently preservation of the full primitive polynomial as the minimal
polynomial under the generic line transformation. One concrete route is the localization
isomorphism between the incidence algebra and the original hypersurface algebra with
independent slope/denominator variables; a_i=c_i t_i−b_i t₀ is the inverse change of
coordinates. This bridge is not yet proved. The accepted minimal-polynomial package
(run 47409560943) supplies the subsequent geometric-domain and absolute-irreducibility
steps once this injectivity/minimality is available.

After that, the already ported MvPolynomial.exists_away_irreducible_map specializes to
algebraic closures of all finite extension fields. The cleared polynomial has uniformly
bounded plane degree. The curve package and its whole-plane wrapper supply C.

## Principal-open correspondence: reuse the existing diagram

Pinned AxiomMath/Stacks commit 012108f61d7f92a6ffc35ec3f263b6da5d438125,
StacksFrontier/FieldTheory/PrimitiveHypersurfaceModel.lean, lines 203–238 of the raw source,
already constructs:
Q = k[t₀,…,tₙ][Y]/(P), γ ∈ Q, T=Q[1/γ],
an injective ι:T→ₐ[k]K, and toT:A→ₐ[k]T with ι∘toT=A.val.
The current theorem discards this diagram and concludes existence of point maps.
Expose the existing diagram; do not rebuild its denominator argument.

Assuming K is the fraction field of A, install the A→T→K tower and use
exists_away_isLocalization_of_fraction_embedding (candidate source blob
9796e9737f5d9b62b3c1c6904dd9ed2ebe4db7fa).
It supplies f≠0 with U=T[1/toT(f)] also an A-localization away from f.
Pinned Mathlib's Algebra.IsStandardOpenImmersion.trans Q T U then gives g∈Q for which
U is a Q-localization away from g. U is a nontrivial domain, so g≠0.
IsLocalization.algEquiv, followed by restrictScalars k, gives A[1/f] ≃ₐ[k] Q[1/g].

This is exactly the equivalence required by the already verified
ProfiniteDomain.PointBounds.common_principal_open_point_bound.
After proving dim(A)=dim(Q)=n+1, it contributes only C_boundary q^n.
The quotient universal property supplies the equivalence between Q→ₐ[k]F and the
actual hypersurface zero-set subtype. Combining gives
|#(A→ₐ[k]F)−q^(n+1)| ≤ C q^n√q + (2(m+1)D+C_boundary)q^n.

The dimension-zero case remains a separate base case: a zero-dimensional geometrically
integral finite-type algebra over a finite field has degree one over that field.
No rationality assumption, analytic-domain assumption, or completion-domain assumption
is introduced anywhere in this reduction.
