# Weak separation, deterministic local residue loads, and deliberately dirty balanced masks

Research only, Erdos661.erdos_661. Run lts-w32-20261210t055516z, generation 110. Root remains open.

## 1. A new deterministic bound without strong block separation

Use the previous full Cartesian additive masks: distinct rational split primes p, chosen Gaussian factors g_p, G their product, and nonzero Gaussian coefficients c_p with g_p not dividing c_p. Each point is a sum of one h_p=c_p G/g_p from each block P_j (size k_j). The colors are A and -A. Exact omission types imply injectivity, no zero point, disjoint colors and exact vector profile count V=product V_j where V_j=k_j(k_j+1)/2. A profile is an unordered pair of slots per block. An omitted p is dirty precisely when its conjugate Gaussian prime divides the vector sum. The norm of a profile with no dirty omissions uniquely identifies its profile by the rational prime nondivision fingerprint.

For p in block j define the local opposite-residue load m_p=max_z #{s in P_j : h_s=z mod conjugate(g_p)}. Fix a tail profile in all other blocks. An unordered local pair containing p has the form {p,s} for a unique s in P_j (including s=p). Dirtiness at p is a single equation in h_s modulo conjugate(g_p). Thus at most m_p local pairs containing p are dirty for each fixed tail. Over the entire actual profile set, at most m_p V/V_j profiles are dirty at p. A union bound, followed by injection of clean profiles into the attained squared norm set, gives

    K >= max(0, V - sum_j (V/V_j) sum_{p in P_j} m_p).

Unlike the strong-tail theorem, this works at arbitrary separation, even overlapping dyadic scales (blocks still disjoint prime lists). It is a count of actual attained labels, not a residue upper envelope.

For a uniform geometric bound assume p_s<=C*p for s,p in the same block, and every c_s has length <=H with H^2 < min p. Then c_s and G are units modulo every conjugate(g_p), as is g_s. The equation h_s=z mod conjugate(g_p) requires z nonzero and g_s=G*c_s/z in that field. For fixed c_s and z, all g_s lie in one affine Gaussian lattice of spacing sqrt(p). Rotate and scale by 1/conjugate(g_p): their enclosing disk has radius sqrt(C), so each integer lattice coordinate lies in an interval of length 2 sqrt(C). At most (floor(2 sqrt(C))+1)^2 integer pairs occur. There are at most (2 floor(H)+1)^2 Gaussian coefficient values (or just 4H when coefficients are scalar integers 1..H times units). Consequently m_p <= M=(2 floor(H)+1)^2 (floor(2 sqrt(C))+1)^2. In particular

    K >= V max(0, 1 - sum_j 2M/(k_j+1)).

If the sum is <=1/2, this entire class has K>=V/2>=n(3/2)^b/2; no root-scale gain, irrespective of weak separation. This theorem does not apply to growing coefficients with no such bound, unbounded within-block scale ratio, sparse type selections, or multiple points per type. Dyadic blocks each contribute bounded weighted mass, but many disjoint dyadic blocks with growing sizes can contribute divergent mass. The theorem is independent of which prime mass exists.

## 2. Actual dirty-rich construction beyond the small-coefficient regime

Choose a nonempty set E of target rational primes from earlier blocks, and let J=product_{p in E} conjugate(g_p), D=N(J). Choose one special slot s* in the final block P_b of size k>=2, which contains no target prime. Let integers r_j satisfy sum r_j=0, e.g. 1 in every early block and 1-b in the final. For a normal slot s in block j prescribe c_s=r_j g_s modulo J. For s* prescribe c_s=(r_b+1)g_s modulo J. These are simultaneous congruences in Z[i], not independent norm envelopes.

Because J is coprime to every chosen g_s, each residue has a Gaussian representative c_s of length <=sqrt(D/2) via nearest integer rounding in the scaled lattice. Adding one of 0,J,2J,3J preserves the residue. Exactly two of these choices have each parity modulo 1+i (J odd), and at most one choice vanishes modulo g_s (p_s>=5). Thus one can prescribe either parity, avoid g_s divisibility, and ensure |c_s|<4 sqrt(D). Force both point parities by varying two slots in the first block, keeping other slot parities fixed.

Every point with a normal final slot is zero mod J, while every point using s* has residue G mod J, a unit. This follows by multiplying c_s=r_j g_s by G/g_s and summing. For any target p and any profile omitting p, its chosen g_p residue is nonzero. Its norm is divisible by p iff both endpoints use normal final slots: the opposite residue is 0, G or 2G according to the number of exceptional endpoints, and both 1 and 2 are units. Hence each target p is dirty on exactly fraction

    binom(k,2)/binom(k+1,2) = (k-1)/(k+1)

of the actual unordered profiles omitting p, independently of other blocks; these dirtiness events hold simultaneously for all targets omitted in a normal-normal profile. For ordered edges the corresponding fraction is ((k-1)/k)^2. This is not just an expected fraction.

Physical bound: |a| <= 4 sqrt(q D) sum_j 1/sqrt(min P_j) <= 4 b sqrt(q D), q=N(G). Therefore R/q <= 4b sqrt(D/q); by selecting the final block with sufficiently large product of primes one gets R/q->0 even if D is the product of all early target primes. The early blocks may have divergent total weighted mass (as in the already proved split-prime tail construction). Taking k->infinity makes the erased fraction tend to one, outside the bounded-coefficient clean-rich obstruction. This does NOT give R^2<q, and we do not claim that stronger cutoff.

Divide all points by their common Gaussian gcd. None of the chosen g_p divides it (exact types), and no conjugate(g_p) for p in E divides it (exceptional points); parity mixture makes its norm odd. The prior primitive-normalization argument applies: if an odd rational prime divides every norm N(a+a'), diagonal and off-diagonal sums show all quotient points lie on a common isotropic line or all vanish, contradicting Gaussian gcd one. The odd norm parity mixture excludes 2. The complete squared spectrum is therefore primitive, without changing any attained cardinalities, exact types, or target dirtiness. All points remain balanced and disjoint.

Important structural warning: writing c_s=r_j g_s+J t_s on normal slots makes normal points exactly J times a new full additive mask with coefficients t_s; after division by J on that subfamily, the same vector-profile burden remains. High simultaneous dirtiness is neither sufficient for norm collisions nor for root-scale compression. The exceptional-to-normal and exceptional-to-exceptional palettes must also be counted. The construction above furnishes a genuine infinite dirty-rich family, but not a little-o upper bound for K.

## 3. Computation and replay

local-load.js/json: 92 bounded-coefficient proposals, three weakly separated block systems. Exact complete palette counts for n=144,512,256 are 6084,46656,10000, all equal V. The exact local loads give nontrivial guaranteed lower bounds 4212 and 15552 at n=144,512. At n=256 the bound is vacuous. The initial pseudorandom generator used low bits of an LCG; trials are correlated and not independent uniform samples. No statistical conclusion is drawn. The selected n=256 configuration slightly increases dirtiness but does not reduce K, and has lower actual radius.

forced-dirty.js/json: 900 proposals across n=9,27,64,81. Uses targets 5,13, exact congruence pools searched in [-20,20]^2 and nearest twelve coefficients, with high-bit deterministic generator. Every best spectrum primitive; one initial n=27 spectrum has gcd 2 and is explicitly retained only as a diagnostic. The dirty fractions are exactly 1/2 for final block size 3 and 3/5 for size 4, simultaneously at both targets. n=9 obtains K=35 versus V=36 (control K=36), but larger actual radius; all other best K=V. No equal-radius improvement. These finite target lists do not establish growing prime mass; the preceding infinite construction does, separately, using CRT.

Separate replay checks 731233 ordered mixed pairs and 2986447 point/profile prime checks across 18 saved configurations, including repeated controls and first candidates. Reconstructs each type from modular roots of -1, uses direct pair enumeration, verifies all profile fingerprints, primitive/nonprimitive spectrum status, radius, complete attained counts, clean label injectivity and exact target erasure fractions. The original and separate replay are same-worker implementations, not an external reviewer. The proof was separately scrutinized for the distinction between chosen/conjugate orientations, nonzero residue when the same slot repeats, Gaussian gcd scaling, and the exceptional mixed pairs.

Next: exploit genuinely different residue classes or a non-Cartesian mask so that high dirtiness also lowers the complete norm palette, instead of merely factoring a large normal subfamily. No upstream filing; root still open.
