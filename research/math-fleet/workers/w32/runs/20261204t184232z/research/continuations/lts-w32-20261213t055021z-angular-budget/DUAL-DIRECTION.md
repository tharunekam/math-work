# Dual collision direction energy and shifted majority Gaussian fans

Research only, Erdos661.erdos_661. No root claim.

## Actual dual collision energy, with no integrality assumption

Let A,B be disjoint finite planar sets of cardinalities M,N, N>=2, with complete cross-distance palette K. For an unordered pair b,b' of distinct B points write m(b,b') for the number of a in A with |a-b|=|a-b'|. Set E_A=sum m(b,b'), T_A=sum binom(m(b,b'),2), Q=binom(N,2). These count actual equality incidences, respectively pairs of distinct pins sharing an actual equal-distance target pair (the two pins need not have the same radius). For any unoriented direction d, write P_C(d) for the number of unordered pairs of distinct points of C in direction d. Let

    S=sum_d P_B(d) P_A(d_perp).

Here d_perp is the perpendicular unoriented direction. Every pair of distinct pins equidistant from the same target pair has difference perpendicular to the target difference, because subtraction of the two squared-distance equalities gives (a-a') dot (b-b')=0. Consequently T_A<=S, and by exchanging the colors T_B<=S with exactly the same S.

At a pin a with actual nonempty fiber sizes f_i, sum f_i=N, sum f_i^2=N+2 sum binom(f_i,2). Cauchy and summation over the M pins give

    M N^2 <= K (M N + 2 E_A).
    E_A^2 <= Q (E_A + 2 T_A) <= Q (E_A+2S).

The second inequality is Cauchy over ALL Q target pairs including zero-multiplicity pairs. In particular

    E_A <= (Q + sqrt(Q^2+8QS))/2,
    K >= M N^2/(M N+Q+sqrt(Q^2+8QS)).

This is a necessary lower bound on the actual K, not an upper bound on K inferred from a congruence cover. In the balanced case, if S=O(n^2 log n), then K=Omega(n/sqrt(log n)); in fact a root witness would require both T_A,T_B=omega(n^2 log n), hence S=omega(n^2 log n). Indeed E_A >= n^2(n/K-1)/2 and T_A >= (E_A^2/Q-E_A)/2, and the latter polynomial is increasing once E_A>=Q/2. The same applies with colors exchanged. For M=n, N=floor(n/H), the exact required bound is E_A >= MN(N/K-1)/2. At fixed H and K <= (epsilon/H) n/sqrt(log n), this requires T_A on the order of at least n^2 log n/epsilon^2 for small epsilon and sufficiently large n. This retains the crucial epsilon/H normalization. No upper bound on F(n) is claimed.

For integer coordinates let d=(dx,dy) be the primitive integer representative of a direction with sign fixed by first nonzero coordinate. Orient each target pair so b'-b=g d, g>0. Define h=(N(b')-N(b))/g=2 b dot d+g N(d), and P_B(d,h) count the pairs. If r_A(d,h)=# {a in A:2 a dot d=h}, then exactly

    E_A=sum_(d,h) P_B(d,h) r_A(d,h),
    T_A=sum_(d,h) P_B(d,h) binom(r_A(d,h),2).

For B=B0+t, replace each h of B0 by h+2t dot d. For T_B,E_B the projection lookup at B0 uses h-2t dot d. These are exact offset-sensitive counts of attained pinned equalities, in contrast to S which ignores the bisector offset. A large overlap of perpendicular directions alone need not create even a single repeated distance.

## Exact prime-power primitive secant fingerprint

Let the coordinates be Gaussian integers, p an odd split prime pi*conj(pi), delta=b'-b nonzero, H=a-b for an actual equal-distance pair. Since N(H)=N(H-delta)>0,

    H/delta+conj(H/delta)=1.

If v_pi(H)<v_pi(delta), then v_pi(H/delta)<0. The ultrametric rule for a sum equal to 1 forces v_conj(pi)(H/delta)=v_pi(H/delta). Thus

    v_pi(delta)-v_conj(pi)(delta) = 2 v_pi(H)-v_p(N(H)).

The symmetric claim holds if the conjugate orientation is strict. If g is the positive coordinate gcd of delta, then v_p(g)=min(v_pi(delta),v_conj(pi)(delta)), so the exact p-exponent of N(delta/g) is |2 v_pi(H)-v_p(N(H))|. In particular whenever both targets have higher pi-valuation than the pin a, the hypothesis holds, because H has the valuation of a while delta has at least the minimum valuation of the targets. This works at prime powers and with arbitrary target central content, unlike a fixed squarefree word decoder.

If two distinct pins collide on that target pair, their difference is an integer multiple of i delta/g. Hence the signed Gaussian imbalance of the primitive difference between pins is the SAME as that of the target pair (multiplication by a unit i and a rational scalar does not alter it). For any selected primes where one actual pin has the strict excess, put D=product p^|2 v_pi(H)-v_p(N(H))|. The spacing between distinct pins on this bisector is >=sqrt(D). For A in a radius-R disk there are at most 1+floor(2R/sqrt(D)) such pins (including pins with no strict excess). Different actual witnesses imposing incompatible signed imbalances cannot share the same pair. This is a dual capacity bound using a witnessed label and valuations, not an assertion that admissible pairs occur.

Consequently S can also be bounded from above by matching the primitive squared norm histograms, or by matching the signed Gaussian imbalance histograms on any set of selected split primes, because perpendicular primitive differences have identical norm and imbalance. These are deliberately weaker envelopes; exact direction/offset counts are the benchmark.

## Primitive, subperiod shifted orthogonal majority fans

Fix odd split primes p_j=pi_j conj(pi_j), all distinct, P=product p_j and g0=product pi_j. Partition them into blocks of size k_l>=3, choose integers 1<=f_l<k_l/2, and use every word s with at most f_l flips per block. The Gaussian g_s has one factor pi_j or conj(pi_j) per selected prime according to the word. Let U be any finite set of nonzero Gaussian multipliers of radius <=r containing 1,2, and require p_j>4r^2 and P>(2r+1)^2. Put

    A={2 g_s v : s allowed, v in U},
    B=i A + u g0,    u in {1,i,-1,-i}.

The endpoints are genuinely distinct within each color: if 2g_s v=2g_t w with s!=t, a flipped Gaussian factor divides one multiplier, contrary to its norm <=r^2<p_j. Within a word multiplication is injective. A has both coordinates even, while each B point has odd coordinate sum (u g0 has odd norm). Thus n=|U| product_l sum_{j=0}^{f_l} binom(k_l,j) per color and the colors are disjoint.

The radius is <=(2r+1)sqrt(P), hence strictly below P and R/P tends to zero as P grows at fixed r. For each mixed edge and each block there is at least one index with both words canonical, since their two flip sets have union size <=2f_l<k_l. At that index all three Gaussian summands 2g_s v, 2i g_t w, and u g0 share pi_j. Thus p_j divides the ACTUAL squared label. No common global divisor is hidden by this coverage: the canonical word with real multipliers 1,2 yields the pairs of quotient labels (5,13), (13,29), (13,25), (5,17) for u=1,i,-1,-i respectively. Each pair is coprime, so the gcd of all labels divides P. For each selected p_j choose a word flipped precisely at j and take the same multiplier 1 in each color. Its displacement 2(1-i)g_s-u g0 is nonzero in both split residue fields: in the pi_j field the first term is a unit and the second zero, in the conjugate field the reverse. So p_j does not divide that label; the complete spectrum gcd is exactly 1.

Each selected prime is canonical in at least half the allowed words by binomial symmetry, so at least n^2/4 mixed edges have guaranteed p_j divisibility. The sum log(p_j)/p_j can be made arbitrarily large even with widely separated finite blocks, by the divergence of the reciprocal sum of primes 1 mod 4 (discarding any finite initial segment). Take each block after the preceding one with reciprocal-log mass at least 1, all primes >4r^2. This is an existence proof for arithmetic coverage and subperiod radius, not an asymptotic palette bound. Since B is a quarter-turn of A translated, the perpendicular direction overlap S is exactly sum_d P_A(d)^2.

However the canonical pin a=2g0 gives an exact obstruction. For target B=2i g_s v+u g0, its displacement is (2-u)g0-2i g_s v. If s is canonical at j then p_j divides the label. If s is flipped, reduction modulo pi_j gives the unit -2i g_s v and reduction modulo conj(pi_j) gives the unit (2-u)g0 (p_j>4r^2>=16, so p_j does not divide N(2-u)). Thus the selected-prime divisibility profile decodes the full target word. Moreover, if two targets of the same noncanonical word have equal labels, reduction of the norm equation modulo pi_j at any flipped j gives v-v' divisible by pi_j: the conjugate of the displacement is congruent to (2-conj(u))conj(g0), a unit, independent of v. Since N(v-v')<=4r^2<p_j, the multipliers must coincide. Every noncanonical class is injective at this pin. Consequently

    K >= n-|U|+1.

This shows exact direction-spectrum matching and every-edge coverage in every prime block still do not compress the full palette in this family. Removing the canonical anchor or moving to larger multipliers is a distinct prospective experiment.

## Experimental review

orthogonal-fan.js runs exact BigInt arithmetic for four majority scopes with two colors related by either parallel or perpendicular copies, four unit shifts each, and four actual parity-disk controls. The same shape and translation magnitude are used for the parallel/perpendicular controls, not the same exact maximum radius. The controls are not assumed optimal. The separate Python replay uses an expanded dot-product distance matrix, column-pair equality incidences and independent direction histograms, not the original pinned-fiber incidence accumulation. All 36 configurations, 711936 complete mixed edges per implementation, 1835680 guaranteed-prime edge checks, and all exact direction and incidence statistics reproduced; the output JSON Git blob is byte-identical to orthogonal-fan.json. All 32 fan configurations have primitive spectra and subperiod physical radii. Quarter-turn copies match all perpendicular direction spectra but do not improve the parallel controls, and the complete attained palettes are dramatically worse than the genuine same-n parity disk. E and T can be extremely small despite large S; at n=256 one orthogonal configuration has S=74206 and T_A=T_B=E_A=E_B=0. The canonical pin is injective in every quarter-turn case. This is a rigorously diagnosed dead end for this fixed small-multiplier family, not a root solution.

Ordinary proof and computational review by the same worker, with independent algorithms, not an external reviewer. The full finite-set and Gaussian valuation arguments are not formalized end to end. Research-only.
