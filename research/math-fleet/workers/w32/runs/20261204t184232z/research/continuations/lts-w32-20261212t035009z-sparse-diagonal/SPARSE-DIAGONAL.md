# Sparse bilateral tag masks: adaptive scalar projection (research only)

Run lts-w32-20261212t035009z-sparse-diagonal. The operations claim generation 143 belongs to lts-w32-20261212t025406z until 04:46 UTC. This is disjoint construction work, not root integration.

## Actual scalar fiber theorem

Let P_i be pairwise coprime positive integers, Q their product, W_i=Q/P_i, S=sum W_i. Use the paired tag residues of the previous Gaussian-content construction, with tag product T odd, coprime to all P_i and S. The row digits are arbitrary masks in [0,k_i-1]^2, possibly depending on tag. Assume P_i>k_i-1. Distinct digit words within a tag are distinct points: reducing each coordinate modulo P_i recovers its digit; different tags are distinct because the real coordinate modulo T is r_t S and S is a unit. A/B tags are disjoint.

Fix ANY A pin with tag r_a and digit word a_i, and a B tag r_b. Put D=gcd(r_b-r_a,T) (product of matching blocks), R=T/D, c=(r_b-r_a)/D; gcd(c,R)=1. Normalized mixed displacement has rows c+R(x_i+i y_i), where x_i,y_i are differences of local digits at the pin. Thus its actual squared distance divided by D^2 is
L=(cS+R X)^2+R^2 Y^2, X=sum W_i x_i, Y=sum W_i y_i.
A matching prime divides the raw squared distance by its square; a mismatching prime does not divide it since S is a unit mod T. Different B tags at the fixed A pin have different exact support, so their actual label sets are disjoint.

For any attained L, define H_i(L) as the set of horizontal difference digits x from the local projection of that tag for which at least one vertical digit y satisfies
 W_i^2((c+R x)^2+R^2 y^2) = L (mod P_i).
This is necessary by reducing the actual norm modulo P_i, and uses no Gram recovery. Let C(L) count tuples x in the product of H_i(L) satisfying
 (cS+R sum W_i x_i)^2 = L (mod R^2).
This additional condition is equivalent to one affine linear congruence modulo R, because 2cS is invertible there. For each such horizontal tuple the actual X is fixed, so the actual Y has at most two possibilities. The map from vertical difference tuples to Y is injective by reducing modulo each P_i (the digit interval has length k_i-1 < P_i). Hence the actual distance fiber at the pin has size <=2 C(L). C is only a necessary-condition count, NOT an attained palette. The experiments check it against actual mixed edges. In particular K >= sum over B tags of |B_t|/(2 max_{L attained for t} C(L)). The maximum may be replaced by any valid uniform bound.

If every P_i exceeds the span of the local normalized squared norms, then the local residue determines the exact local norm. Reducing that local norm mod R^2 fixes x modulo R, since 2c is a unit mod R. Therefore |H_i|<=ceil(k_i/R). This yields K >= sum_t |B_t|/[2 prod_i ceil(k_i/R_t)]. If k_i <= min_t R_t for all i, K>=n/2, for completely arbitrary tag-dependent masks, even when every normalized edge at the selected pin has large nonunit content. No off-diagonal decoding, genericity, density, or Gaussian gcd assumption is needed. More generally, if only some rows have diagonal recovery, the bound uses ceil(k_i/R) there and k_i elsewhere; the global congruence permits one undecoded row to be bounded by ceil(k_i/R) instead of k_i after fixing other horizontal digits. A convenient sufficient diagonal threshold for the equal quota k and least CRT residues is P_i>2R^2 k^2, because |c|<R and |x|,|y|<=k-1.

This rules out sparse high-content masks in the large-complement regime and permits compact numerical weights where the previous Gram separation fails. For fixed h,g,k, external moduli may be products of split-prime blocks congruent to 1 mod T, with S coprime to T when g is coprime to T, or chosen to make S a unit otherwise. Large block products ensure diagonal recovery and arbitrarily small radius/Q. The theorem applies to actual coordinates only, not a claimed positive asymptotic construction.

## Exact test and review

The separate source constructs tag-dependent sparse B masks with each normalized local row at the zero A pin divisible by the fixed Gaussian integer w (norm 2 or 5). A masks are deterministic evenly spaced word selections; controls retain quota and moduli, not endpoint radius. It enumerates all ordered mixed pairs for compact, intermediate and large numerical moduli, independently expanding each scalar norm via the dot-product identity as an arithmetic cross-check. Every designated prime support, disjointness, actual pin fiber bound, and forced-content mask is asserted. The modular candidate count is only an upper bound on fibers. Some compact configurations exceed the CRT period; the result flags them individually. Finite palette improvements are not a solution. Source is executable Node JS, arithmetic uses BigInt, prime search is trial division. Same-worker proof review and arithmetic check only, not an external reviewer.

The legacy STATE is at worker level, still records generation 136; the run-level CLAIM/STATE paths are absent. The current foreground registry controls ownership. The earlier research job IDs 145464643391 (47454568642), 145472991187 (47457039329), 150425192896 (48910753747) all returned completed/success. No new Lean compile or official root acceptance is claimed.
