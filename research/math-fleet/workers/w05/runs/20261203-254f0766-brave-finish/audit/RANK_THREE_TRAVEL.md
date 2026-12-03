# An explicit travel bound for a rank-three ray

This auxiliary paper argument assumes the order-two impossibility, the rank step and the one-high-coin local descent of the companion notes. Let A be the first nonbinary coin, B the preceding binary power, Q a binary power dividing B and s=log₂(B/Q). Assume that f(N+tQ)≤3 for every integer t≥0 and N≥A. A contradiction follows whenever s≥32 and N≤2A−B/4.

For s≥32, write V_j(s)=Σ_{i=0}^j binom(s,i) and put

    K(s)=3·2^ceil(s/2)+1,
    U(s)=4V_3(s)+2K(s)V_2(s),
    D(s)=(U(s)+4)2^(−s).

Inspect U(s)+1 consecutive ray sites starting at N, subject to the travel estimate below. If all optimal representations involving a nonbinary center use only grid-aligned residual bits, their centers occupy one residue modulo Q. Different nonbinary-center differences have multiplicity at most two. Since the sites are below 2A and centers lie in [A,2A), their number K satisfies K(K−1)≤4A/Q<8·2^s, whence K≤K(s). Each center covers at most 2V_2(s) totals and binary-only representations cover at most 4V_3(s). This contradicts the choice of the inspected length.

At a fractional site n in this interval, use the local descent by adjoining missing grid digits until length four, then deleting least digits until the final failed mask. The new height must again be three since an entire progression of height at most two is impossible. Thus there were no deletions before the final failure. The new step Q' is fractional and hence at most Q/2. There is at least one fractional binary digit in the original optimum. If the fixed high anchor comprises one coin and there is only one binary digit, the extension adds Q and 2Q. With two binary digits and one anchor it adds one missing grid power, at most 2Q. A two-coin fixed anchor including B and one fractional digit needs only Q. These exhaust the options. Consequently the new start is n plus at most 3Q and is still at least A. If N was a multiple of Q, the new start is also a multiple of Q'. The proof does not require that initial alignment.

The new start advances by at most D(s)B, including the whole search width. The geometric budget follows from D(s+2)≤(3/5)D(s) whenever s≥32. Indeed K(s+2)≤2K(s). Each summand of V_2 grows by at most (s+2)(s+1)/(s(s−1))≤6/5, and each summand of V_3 grows by at most (s+2)(s+1)/((s−1)(s−2))≤12/5. The factor 2^(−s) decreases by four. Exact integer evaluation gives

    Σ_{s≥32} D(s) ≤ (5/2)(D(32)+D(33))
                   = 1072585685/4294967296 < 1/4.

Every stage visits a larger integer s. The common budget shows inductively that the entire current search window stays strictly below 2A, including the terminal window. A fractional transfer at each stage would strictly lower the nonnegative integer exponent of Q indefinitely. Thus the proposed ray is impossible. A first departure with initial s<32 is not eliminated by this uniform estimate alone.

## A shorter bound from a fixed shift

The same reasoning works from an arbitrary-phase start N≥B. A purely binary shortest representation of a site n≥B contains B, since lower bits occur at most once and their sum is less than B. If this representation has a fractional bit, retain all of its copies of B as its fixed nonempty anchor. It has either one B with one or two lower digits, or two copies of B with one lower digit. In all three possibilities the missing powers added to reach four terms total at most 3Q, and the fixed anchor remains shortest by deletion. The rank-step predecessor is at least B. A fractional representation with a nonbinary center uses the previous argument. This gives the same strictly finer step, advance at most 3Q, and new start at least B.

In a wholly aligned window below 2A, assign every site a center C and residual e. If it uses a nonbinary coin, take that coin as C. Otherwise take one B as C. Every assignment has value C+Qe with C in the actual coin set and e a sum of at most two normalized powers from {1,2,…,2^s}. Binary carrying shows that the allowable e form a set E of size at most

    M(s)=2+(s+1)+binom(s+1,2).

The one extra value beyond ordinary subsets of the s+1 positions is 2^(s+1), from repeating the top power. Every e in E has ordinary binary weight at most two.

There are no two nonnegative integers of ordinary binary weight at most two differing by 73. After cancellation the largest surviving power P lies on the positive side, since two smaller distinct powers sum to less than P. The negative side is at most 3P/4, so P≤4·73 and P≤256. Enumerating the 46 subsets of size at most two of {1,2,…,256} verifies the assertion. In Python:

    from itertools import combinations
    masks={sum(w) for j in range(3)
           for w in combinations([1 << i for i in range(9)],j)}
    assert len(masks)==46 and all(x+73 not in masks for x in masks)

Take two sites spaced by 73Q. If their residuals are e,e', their centers have the fixed nonzero signed difference Q(73+e−e'). There are at most two corresponding ordered center pairs, by the known difference multiplicity bound for actual denominations. For a fixed residual pair and centers the first site is determined. Consequently a wholly aligned run of W consecutive sites satisfies W−73≤2M(s)², including at arbitrary initial phase. Taking U(s)=73+2M(s)², the entire travel charge for a stage is (U(s)+3)Q: its U(s)+1 tested sites span only U(s)Q.

For the explicit polynomial P(s)=76+2M(s)², the normalized budget from s onward is

    2^(−s) Σ_{j=0}^4 2 Δ^jP(s).

Here Δ denotes forward differences. This follows by the Newton expansion of the polynomial and the ordinary generating function Σ_{m≥j}binom(m,j)2^(−m)=2. Some exact tail charges are listed below.

| Starting s | Maximal total charge divided by B |
| --- | --- |
| 20 | 33365/131072 |
| 21 | 79133/524288 |
| 22 | 93203/1048576 |
| 23 | 27271/524288 |
| 24 | 63463/2097152 |
| 25 | 146885/8388608 |

Each bound alone gives a contradiction for a rank-three ray whenever its start plus that charge is at most 2A, taking a strictly smaller charge than the available corridor to avoid endpoint equality. No unknown absolute height or limit is involved in these tail estimates. For arbitrary fixed h the same one-window argument works with residual binary weight at most h−1 and a positive shift outside the differences of such masks. The strict-height descent and a corridor across all changes of h still need independent control in that generality.
