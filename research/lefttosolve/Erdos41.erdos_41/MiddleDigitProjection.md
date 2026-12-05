# Exact middle-digit projection obstruction (arbitrary carries)

This is a written restricted result, not a solution of Erdos41.erdos_41. It extends the branch's QuotientTowerPacking.md from congruence projections to arbitrary contiguous internal digit blocks, with no assumption of compatibility across levels or modular uniqueness. In particular, it rules out widespread reuse of sparse earlier templates at *any* balanced digit substring.

## Finite bound

Let b>=2, M=b^d, q=b^l, r=b^k, 0<=l, 1<=k, l+k<=d. Define pi(x)=floor(x/q) mod r, using Euclidean floor and residue even for negative x. Let P be an ordinary integer B3 subset of [0,M), let m=|P|, and n=|pi(P)|. For nonempty P,

    (m-n)^3 r <= 18 M n^2, hence
    m <= n + (18 M n^2/r)^(1/3).                       (1)

For every integer x write x=q(rh+s)+v with 0<=s<r, 0<=v<q. If pi(x)=pi(y), then the middle digit of a+x-y is pi(a)+e mod r for some e in {-1,0,1}: the low remainder v_a+v_x-v_y belongs to (-q,2q), so its Euclidean quotient by q is one of these three integers. There is no assumption on the high digits.

Let n_t be the occupancy of digit t, u=max n_t, and T=sum_t n_t(n_t-1). Fix a digit s attaining u. Construct signed triples a+x-y with pi(a)=s and pi(x)=pi(y), with y different from both positive terms. For pi(x)=s order the two positive terms a<=x; for pi(x)!=s use a as the unique positive term of digit s. The number of such labels is

    L=u binom(u,2)+u sum_{t!=s} n_t(n_t-1)
     =u[T-u(u-1)/2] >= uT/2.

All signed outputs are distinct: equality of two outputs gives a positive triple-sum equality after moving the negative terms across. B3 forces multiset equality; since the negative entry was different from both positive entries in each label, it must agree with the other negative entry. Cancel it and recover the positive multiset, hence its uniquely designated order. No output lies in P, by padding the resulting pair-sum equality. In particular, this remains true for repeated positive terms.

All outputs lie in [-M,2M). This interval contains exactly 3M/r integers with any fixed middle digit, because its length is three times M and qr divides M. At most three digits s-1,s,s+1 modulo r can occur, so L<=9M/r. By Cauchy-Schwarz, T>=m^2/n-m, and u>=m/n. Thus

    18M/r >= uT >= m^2(m-n)/n^2 >= (m-n)^3/n^2,

which proves (1). The empty case is trivial. For a fixed template R of allowed middle-digit values, apply (1) to the subset of an arbitrary B3 set having pi(x) in R; replace n by |R|, since the right side of the bound on m is increasing in n.

## Uniform avoidance of sparse templates

Let A be a putative critical-density infinite ordinary B3 set, so |A intersect [0,M)|>=c M^(1/3) eventually for c>0. Fix 0<theta<1/2. At each digit length d and each balanced block with theta*d<=k<=(1-theta)*d and 0<=l<=d-k, allow any predetermined template R_{d,l,k} with |R_{d,l,k}|<=C r^gamma for a fixed 0<=gamma<1/2. From (1),

    |{x in A intersect [0,M): pi(x) in R_{d,l,k}}| / M^(1/3)
       <= C r^gamma/M^(1/3) + (18 C^2)^(1/3) r^{(2gamma-1)/3}.

For gamma<=1/3 both terms vanish as a power of M, uniformly over balanced blocks. More generally gamma<1/2 also works if gamma(1-theta)<1/3; if this fails, restrict the upper block length to k/d<1/(3gamma) by a fixed margin. This explicit restriction is necessary for this proof.

In particular take R_{d,l,k}=A intersect [0,r). Counting unordered triple sums gives |R|<= (18r)^(1/3). Then gamma=1/3, and for every balanced block the displayed ratio is O(M^(-theta/9)), with constants independent of d,l,k. There are at most d(d+1)/2 blocks. Consequently

    |{x in A intersect [0,b^d): some balanced contiguous digit block of x
                             encodes an element of A}| 
       = O_b(d^2 b^{d(1/3-theta/9)}).

Leading zero padding is allowed, and the statement also holds for finite B3 prefixes with the templates taken from that same prefix. Thus in a critical-density counterexample, a fraction tending to one of all elements in [0,b^d) must have *no* balanced digit substring encoding an earlier element of A. This holds simultaneously for high prefixes, low suffixes, and all internal substrings. It rules out positive-density generation by recycling any such substring, rather than just a compatible residue tower. A general B3 set need not recycle its digit substrings.

A second consequence: for any P of critical size m>=c M^(1/3), its projection on every digit block has n>=min(m/2, (c^3 r/144)^(1/2)). Indeed if n<m/2, (1) gives (m/2)^3 r<=18M n^2. This extends the elementary square-root support bound to arbitrary middle digit blocks.

## Exact sanity checks

The companion Python test directly enumerates all signed labels, checks injectivity, exclusion of original points, the three possible middle digits including negative output carries, and the integer form of (1). It uses 32,866 nonempty digit-template instances, 20,852 with m>n, and 179,758 exact signed-label checks. All passed. Finite checks are not a proof of the asymptotic root.

Distinct from the desk's typical-scale continuum obstruction and the branch's compatible quotient tower: here there is no homomorphism for the middle digit map; the exact carry is absorbed into a three-digit capacity. The root remains unresolved; no claim of historical priority or upstream root submission.
