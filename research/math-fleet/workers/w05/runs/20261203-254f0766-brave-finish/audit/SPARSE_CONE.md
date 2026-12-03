# An all-height sparse-cone theorem with an explicit physical budget

Let B be the last binary power before a first nonbinary coin A, and suppose the root hypotheses hold. Let Q be a dyadic divisor of B and write s=log₂(B/Q). If N≥B, h≥1, 10h≤s, and

    N ≤ 2A − (38359/1000000)B,

then f(N+tQ)≤h cannot hold for all t≥0. In particular a margin B/16 suffices uniformly in both height and dimension. The proof uses the positive-difference multiplicity bound two and the paper single-step lemma. It uses no finite-height covering table. This proves a sparse region of the root problem.

## A fixed shift for every height

Let w(n) be the least number of terms in a signed expansion of n by powers of two. Equal powers of like sign can be carried, and opposite powers can cancel, so a shortest expansion uses pairwise different positions across the two signs. Inserting one signed unit gives |w(n+1)−w(n)|≤1. Parity shows w(2n)=w(n) and w(2n+1)=1+min(w(n),w(n+1)). Consequently w(4n+1)=1+w(n): applying the odd formula leaves the minimum of w(n) and w(2n+1), and the latter is at least w(n). Starting at zero and iterating gives

    d_m = (4^(2m+1)−1)/3,        w(d_m)=2m+1.

No two integers each having ordinary binary weight at most m can differ by d_m. For numerical work the smaller missing shift 19093 is valid at m=4. After canceling a candidate pair of four-bit masks, its highest surviving bit P would satisfy P≤16·19093<2^19. All 5036 masks of weight at most four in these nineteen positions were checked against the shift. The general proof below uses d_m as displayed.

## Aligned sites and phase changes

Consider any interval of consecutive sites of the proposed ray lying in [B,2A). If an optimum uses a nonbinary coin, it uses just one. If the optimum is wholly binary, it contains at least one B: all smaller powers are distinct by carrying, and their sum is below B. Select that nonbinary coin or one B as an actual center. In an aligned optimum the remaining digits are multiples of Q. In normalized units their sum e can be paid by at most m=h−1 unrestricted binary coins through 2^s. Its canonical form consists of copies of the highest power and distinct lower bits. Hence the exact residual alphabet size is

    M_m(s) = Σ_{i=0}^{min(s,m)} (m−i+1) binom(s,i).

If all W sites are aligned, choose their center-residual assignments. Sites d_m Q apart have distinct centers, since their normalized residual difference cannot be d_m. Each ordered pair of residuals determines a nonzero signed center difference, which occurs at most twice among ordered pairs of actual denominations. A fixed center and residual determine a unique first site. The count of starting sites therefore gives W−d_m≤2M_m(s)². This uses neither a zero phase nor an assumption about a unique B coin in the representation.

It follows that an interval of d_m+2M_m(s)²+1 sites must have a fractional optimum. As in LOCAL_DESCENT.md, retain the high anchor (including copies of B) and adjoin the least missing aligned powers to that optimum until the length reaches h+1. The added total is at most (2^h−1)Q. Delete smallest non-anchor bits until the last failed augmentation. RANK_STEP supplies a new ray of height 1≤h'≤h. Its start N' is at least B and at most the fractional site plus (2^h−1)Q. Writing Q' for the new step and s'=log₂(B/Q'), the scale bound is

    2^h' Q' ≤ 2^(h−1)Q,      hence s'−h' ≥ s−h+1.

For the scale bound, when the least retained bit is at least Q, one fractional bit and every preceding aligned power were deleted; some appended power survived and the appended set filled all earlier holes. When the least retained bit is below Q the bound is immediate. The fixed anchor is an optimal submultiset of mass at least B. The proof covers pure binary anchors too. Since 2^hQ≤B, all needed powers are available and RANK_STEP applies.

These inequalities imply that h'/s'≤1/10 if h/s≤1/10: indeed s'≥s−h+h'+1≥9h+h'+1≥10h'. The integer s−h strictly increases, so the same pair (s,h) never repeats. Moreover a transfer strictly decreases the integer log₂(2^hQ), so a successful transfer at every stage of a single system is impossible.

## Accounting for every reachable state

At dimension s the possible heights number at most 1+floor(s/10). Put H=floor(s/10), m=H−1. Each of their complete search windows plus the possible advance to the new start costs at most

    [d_m+2M_m(s)²+2^H] 2^(−s) B.

Both d_m and M_m(s) increase with m. A transfer is allowed to skip dimensions or to lower the raw dimension; the bound sums all possible pairs, so includes every such trajectory and the entire terminal search interval. Even when a new start lies earlier than the last examined site it remains at least B, and the sum still gives a valid upper bound on all future positions.

For s=10,…,1023 the exact rational sum over this union has value approximately 0.038349424813117886. From s=1024 onward, write V(s,m)=Σ_{i≤m}binom(s,i) and use

    M_m(s)≤(s+1)V(s,m)≤(s+1)(10/9)^s 9^(s/10).

The last inequality follows by evaluating the binomial expansion at 1/9. The integer inequality 10^100<2^47·9^90 therefore bounds the contribution per state by 4(s+1)²2^(−3s/50), including the shift and extension terms (d_m≤2^(4H)). Multiplying by at most s+1 states per dimension, then using (s+1)³≤2^(s/32) for s≥1024, bounds the remaining total by 4Σ_{s≥1024}2^(−s/40). The cubic estimate holds at 1024 and the logarithmic derivative thereafter is at most 3/(1025 log 2)<1/32. Grouping integers into blocks of forty bounds the series by 320·2^(−25). The finite rational charge plus that analytic upper tail is less than 38359/1000000.

Thus all tests stay strictly below 2A, so at every step there is a fractional transfer. The strict integer descent precludes an infinite chain, as required.

Replay the arithmetic with `python audit/check_sparse_cone.py` in the saved checkpoint, or the corresponding publication-audit path in the working checkout. The independent finite and analytic charges appear in sparse-cone-check.json. The theorem, including its mathematical inputs, remains a paper result.
