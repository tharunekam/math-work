# Farey packing after a whole coprime block, uniformly in its length

Suppose the ordinary Euler-ratio distribution has bounded upper symmetric density at a fixed interior x. For positive squarefree labels B write R_B=φ(B)/B, T_B=1/(R_B−x), e_B=B/T_B and q=R_B T_B. Fix C>0 and a moment j≥0. Only sufficiently large q (depending on x,C,j) is needed.

Append a squarefree block d>1 coprime to B. Assume gcd(d,φ(d))=1. This internal condition holds when each newly appended prime is coprime to all earlier shifted interactions in the block, that is, no prime in the block divides another block prime minus one. It includes a run of genuine one-at-a-time insertions satisfying gcd(A,p−1)=1 at every step. There is no assertion that every original successor has this property. Write t=d−φ(d) and y=d/t. A positive terminal m=Bd has y>q. Use the true weights V_j(m)=(log m/log T_m)^j/(e_m(log T_m)^2).

For any h≥1 set M=2^(h−1). On any subset of the blocks satisfying

    ω(d)≥h,                 0<t²(y−q)≤C M,

the sum of V_j(Bd) is at most O_(x,C,j)(1) times its greatest term. The constant is independent of h, B and the number of prime insertions. Every eligible d also satisfies

    d/M ≪_(x,C) B log(2B).

In particular one may use h=ω(d) separately for the rank restriction

    ω(d) ≤ [log B+log log(2B)+O_(x,C)(1)]/[log q−log 2].

For a reduced rational x=a/b the size bound sharpens to d/M ≪_C bB for large q, without a density hypothesis. Thus a core of bounded normalized height cannot have arbitrary-length qualifying coprime descendants.

## Exact reduction and parity spacing

The fraction y has reduced numerator d since gcd(d,t)=gcd(d,φ(d))=1. It consequently determines the whole block d, irrespective of its length or ordering. The reduced fraction y−1=φ(d)/t has numerator divisible by M, since all but at most one of the primes dividing d are odd. Any two distinct eligible slopes therefore differ by at least M/(t_1 t_2).

Set a'=1/[t(y−q)]. Direct multiplication of R_m=R_B R_d yields

    e_m=e_B/a',                 T_m=T_B d a'.

Every prime of d is at least y since R_d≤1−1/P⁻(d), so P⁻(d)>q. Also t≥d/P⁻(d)≥2^(ω(d)−1)≥M. From t/a'=t²(y−q)≤CM we have a'≥1/C.

In a dyad H≤a'<2H all denominators satisfy t≤2CMH. Two denominators t_1≤t_2<MH cannot occur: the two slopes lie above q within 1/(Ht_1), yet are separated by at least M/(t_1t_2)>1/(Ht_1). The remaining slopes are in an interval of length 1/(MH²) and have separation at least 1/(4C²MH²). There are at most 2+4C² slopes in the whole dyad. The common power of two is essential for a bound independent of h at this enlarged determinant threshold.

## Weight control, including exceptionally small offsets

We have d=qt+1/a'≤Cq M a'+1/a'. Since a'≥1/C and q is sufficiently large, d≪_C q M a'. On the other hand, M≤d^(log 2/log q) because every prime of d exceeds q. Taking q≥4 gives d≪_C (q a')² for all such blocks. Finite upper density supplies the individual cylinder inequality T_m≪_x m log(2m) (omitted-primorial-successor-rows.md, blob 875753f5af56c5139f16110d126b74f313790aa6). Consequently a'≪_x e_B log(2Bd); multiply by q and use the exact q e_B=φ(B)≤B. Together with the polynomial bound for d this gives log(2Bd)≪_(x,C)log(2B). Indeed if Z=log(2Bd), then Z≤3log(2B)+2log Z+O_(x,C)(1), which implies the claim. Substitution yields the displayed d/M estimate. At a rational centre the positive quantity b e_m is an integer, whence a'≤b e_B directly. The rank ceiling follows from q^ω(d)<d and M≤2^ω(d).

For all eligible blocks log(Bd) is comparable with log(2B). Also log T_m is comparable with log q+log(2+a'): the lower bound follows from d>q, T_B comparable with q and a'≥1/C; the upper bound follows from d≪(q a')². Thus the moment weight is comparable with

    [log(2B)^j/e_B] · a'/[log q+log(2+a')]^(j+2).

Every dyad has O_C(1) terms. Going down a dyad from a largest value reduces the numerator geometrically while increasing the reciprocal of the denominator by a factor bounded by (1+O(1/log q))^(j+2). For sufficiently large q the resulting geometric series converges uniformly. Equivalently compare values in any dyad with its upper endpoint and sum dyadic upper endpoints backwards. The preceding size bound makes the set of eligible integers d finite for fixed B, so a greatest value exists. This proves the sum-to-maximum bound for every subset, including the empty case interpreted as zero.

The individual cylinder moment estimate V_j(Bd)≪_(x,j)1/log(2Bd) now yields O_(x,C,j)(1/log(2B)) for each fixed h. For the union with the adaptive threshold C·2^(ω(d)−1), split into the exact ranks and use the rank ceiling. The resulting complete row over qualifying lengths is O_(x,C,j)(1/log q), with no bounded-height assumption. These are per-core estimates. Unrestricted cores, noncyclic blocks and the larger determinant gaps remain possible sources of a signed excess.

The exact checker constructs cyclic squarefree blocks of up to five primes, checks the defect and rational identities against genuine Euler ratios at rational trial centres, and tests the parity-spaced dyad counts. Finite examples are controls for the arithmetic; the cylinder and weight estimates are analytic.

### Linear dependence of the counting constant

For a' in [H,2H), split the remaining denominators by 2^k MH≤t<2^(k+1)MH after the at-most-one smaller item. The interval in y has width at most 1/(2^k MH²) and distinct fractions are separated by at least 1/(2^(2k+2)MH²). This gives at most 1+4·2^k per block, hence O(1+C) total. For q>2 all primes of d are odd, giving the optional larger common divisor 2^h of φ(d) when ω(d)≥h.
