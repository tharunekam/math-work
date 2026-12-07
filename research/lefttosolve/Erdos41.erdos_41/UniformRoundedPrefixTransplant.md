# Uniform rounded dilations for arbitrary finite B_h prefixes

Let P be a normalized increasing m-site B_h row through M, and A an infinite increasing B_h sequence of nonnegative integers, allowing repetitions in h-sums. For every h≥2 there exist a positive rational λ, an integer offset r>hM, and a subsequence T of A obtained by deleting at most m sites such that

    P ∪ {r+⌊λt⌋ : t∈T}

is a B_h sequence beginning with P. One may take λ≤C_h(m+1)^(2h−3) and r≤hM+C_h(m+1)^(2h−3). The constants depend only on h, independently of the magnitude or divisibility of the old sites. For h=3 one may take Q=64(m+1)³, Q≤λ≤2Q and 3M+3<r≤3M+3+Q.

For every h≥3 there is also an eventual version with λ≤C_h(m+1)^(2h−4) and r≤hM+C_h(m+1)^(2h−4), after finitely many deletions from A. For h=3, Q=64(m+1)² suffices in this version. The rounded images differ by less than one unit from the single affine template r+λt.

## A uniformly bounded exceptional interval length

For Δ≥0, e>0, and Q≥2e, consider all λ∈[Q,2Q] satisfying |Δ−kλ|≤e for at least one integer k≥1. Their total length is at most 6e, with no dependence on Δ. If the eligible indices are nonempty, let k₀ be the smallest. Then Δ≤2Qk₀+e. Every eligible k satisfies k≤(Δ+e)/Q≤2k₀+1, giving at most k₀+2≤3k₀ candidates. Each forbids an interval of length at most 2e/k₀. All these intervals are closed, with rational endpoints when the input parameters are integers. Requiring a strict total measure margin leaves an open interval and permits a rational choice.

Write S_j for the old unordered j-term sums, with S₀={0}. There are at most C(m+j−1,j) such sums. The B_h condition implies uniqueness of all shorter sums at their own length, by padding at one old site and cancelling the padding.

## Selection for the uniform bound

Fix Q a sufficiently large integer multiple, depending only on h, of (m+1)^(2h−3).

1. For each number t of tail entries with 2≤t<h, reject stretches for which a positive difference of two members of S_(h−t) is within t of a nonzero integer multiple of λ. There are O_h((m+1)^(2h−4)) target differences counted with multiplicity. The preceding estimate bounds their combined exceptional length by the same order of magnitude.
2. Call an unordered pair of distinct members of S_(h−1) bad if its positive difference lies within one of a positive integer multiple of λ. The integral of the bad pair count over [Q,2Q] is at most 6 C(|S_(h−1)|,2). The set of stretches with more than m bad pairs has length at most this integral divided by m+1, which is O_h((m+1)^(2h−3)). Choose a rational stretch outside both exceptional sets. For each bad pair there is at most one possible positive source difference k since λ>2. By B₂ the source realizes k at most once. Delete one endpoint of that realization if present. This costs at most m deletions.
3. Choose r among Q successive integers starting strictly above hM+h. For every unequal positive pair of tail counts j<k≤h and every U∈S_(h−j), V∈S_(h−k), forbid r with

       dist((k−j)r−(U−V), λℤ)≤h.

   There are O_h((m+1)^(2h−3)) such pairs and old-sum choices, since j+k≥3. For any one choice the interval of possible (k−j)r has length at most hQ, meeting at most h+2 relevant multiples of λ after enlarging by h at both ends, when Q≥2h. Each multiple costs at most 2h+1 integers r. A sufficiently large h-dependent prefactor in Q leaves an admissible integer r.

Purely old sums are smaller than every sum with a tail entry. For two nonzero unequal counts the last phase condition prevents equality because replacing all floors by their arguments changes either tail sum by a nonnegative error strictly below its own number of terms, hence changes their difference in absolute value by less than h. For equal counts t≥1, unequal *unrounded* source sums would put an old-sum difference within t of a nonzero integer multiple of λ. In the pure-tail case the old difference is zero, which is impossible since λ>h. For 2≤t<h it was excluded in step 1. For t=1 it cannot occur after removing the realized differences in step 2. Finally if the source sums agree, their same-length multisets agree by B_h, the rounded tail terms cancel exactly, and the remaining old multisets agree. This verifies the graft.

For the advertised cubic constants, step 1 removes length at most 12 C(m,2). Step 2 removes at most 6 C(H,2)/(m+1), where H=m(m+1)/2. Their sum is less than Q=64(m+1)³. In step 3 the three phase tests use Hm+H+m≤(m+1)³ parameters and coefficients 1 or 2. Each parameter excludes at most four relevant multiples and at most seven integer offsets per multiple, giving <Q rejected offsets.

## Saving one power with cofinite thinning

Take h≥3 and Q a sufficiently large h-dependent multiple of (m+1)^(2h−4). Retain the first stretch selection step, and permit any finite number of bad pairs in the second step. In step 3 impose every unequal-count phase constraint except the case (j,k)=(1,2). The remaining choices have j+k≥4, so at most O_h((m+1)^(2h−4)) old-sum parameters remain. For h=3 these are precisely the one-versus-three and two-versus-three tests, using at most H+m parameters. The stated Q=64(m+1)² suffices.

Given an old-sum choice in the remaining one-versus-two case, write x,y for the source terms on the two-tail side and z for the term on the one-tail side. The possible collision requires λ(x+y−z) to lie within two units of U−V−r. Since r>hM+h this target is negative, and λ>4 permits at most one integer value of x+y−z. A negative signed target in a B₃ source has at most one representation, with positive pair unordered: equality of x+y−z and x′+y′−z′ forces {x,y,z′}={x′,y′,z}, and neither x nor y equals z, hence z=z′. Delete that site when present. There are finitely many old-sum choices. Thus the remaining set is cofinite in A and yields the smaller stretch.

## Rank prices and the canonical path

Suppose a_i≤D i^β for a fixed β>0, with one-based ranks, and write c_P=max p_i/i^β. After at most m deletions, the ith surviving source term is at most a_(i+m), while the corresponding new rank is precisely i+m. The uniform construction therefore satisfies

    sup_i b_i/i^β ≤ h c_P + C_h(D+1)(m+1)^(2h−3).

For the cofinite version, limsup b_i/i^β ≤ C_h(m+1)^(2h−4) limsup a_i/i^β, for h≥3. These results concern the actual integer outputs of the rounded map. The [prime construction](PrimeModulusCanonicalStabilization.md) gives an alternative retaining an exact integral affine map.

For h=3 and β=3 assume an infinite D-cubic B₃ source exists. Let g_i be the ordinary greedy sequence beginning at zero. Its known finite obstruction count gives g_i=O(i⁵) and hence c_{g[1,m]}=O(m²). The uniform theorem supplies an infinite B₃ extension of this entire greedy prefix under coefficient O((D+1)(m+1)³). Every lexicographically least path under any such coefficient must therefore agree with greedy through rank m, since no lexicographically smaller initial segment is even locally B₃. In particular the canonical cap-E paths agree with ordinary greedy for at least c_D E^(1/3) ranks once E is sufficiently large. This is a conditional implication and does not supply the assumed infinite D-cubic source.
