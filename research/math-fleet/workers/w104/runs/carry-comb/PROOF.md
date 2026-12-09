# Exact low-complement-weight chart for two inverse subfield restrictions

This is an ordinary mathematical extension of ../torus-subfields/CONNECTED-SUBFIELDS.md, not a solution of the registered universal statement or an official Lean verdict.

Let a,b be incomparable positive divisors of n=lcm(a,b), h=gcd(a,b), M=2^n-1. Suppose d in [1,M-1] restricts to inverse Frobenius rotations in degrees a and b. The rotation indices agree modulo h (for h>=2 use the order h of 2 modulo 2^h-1; for h=1 the condition is vacuous). CRT gives a common index modulo n. Rotate once so d=-1 modulo both subfield moduli. Put e=M-d and w=wt(e). Weight is invariant under this rotation. The inverse orbit itself corresponds to w=1.

**Theorem.** There are no normalized complements of weight 2 through h+1. For r=1,...,h, the normalized complements of weight h+1+r are exactly 2^(r-1) distinct integers. Define p,q in [1,n] by
  p=0 mod a, p=-h mod b;
  q=-h mod a, q=0 mod b.
Both are >=2h, <=n-h, and p+q=n-h by CRT. Put
  A=2^(n-h)+2^(n-2h)-2^(p-h)-2^(q-h).
The complete normalized noninverse chart in the band w<=2h+1 is
  d=A*k-1, 1<=k<2^h,
  w=2h+1-v2(k).
This chart is arithmetic: test coprimality separately. It does not assert differential uniformity for its members.

Proof. Reduce the w bit positions of e modulo each divisor, cyclically carrying pairs of equal positions into one at the successor position. Each step reduces the number of terms, and the terminal distinct bitset must equal the single digit at zero (the sum lies between 1 and the modulus and has residue 1). Thus the carries define a full binary tree for each divisor, whose labeled leaf depths u_i and v_i satisfy 1<=u_i,v_i<=w-1 and i+u_i=0 mod a, i+v_i=0 mod b, where i is the original bit position. Consequently u_i=v_i mod h. Since n=lcm(a,b), distinct positions imply distinct ordered depth pairs.

In the band w<=2h+1 each possible depth has at most two congruent opposite depths, hence each tree has at most two leaves at a given depth. Any full binary tree with this property is a comb: at its deepest level the positive leaf count must be even, hence two; the level above has one internal node and an even total number of nodes, so exactly one leaf, unless it is the root. Inductively every level above has one internal node and one leaf until the root. Thus both profiles have height H=w-1, one leaf at each depth 1 through H-1, and two at H. If H<=h, the deepest depth admits only itself as opposite depth, contradicting distinct pairs.

Write H=h+r, 1<=r<=h. The repeated congruence classes are depths j and h+j for 1<=j<=r. For j<r the two singleton leaves can match diagonally or cross, independently. At j=r the margins are (1,2) on each side; the only binary incidence matrix with these margins contains the three edges (r,H),(H,r),(H,H). Other classes are diagonal. Conversely every such matching gives distinct CRT positions: depths are in [1,2h], and a,b>=2h. Its projection in each divisor is the comb multiset, whose power sum is 2^a or 2^b, so it has the required residue. This proves necessity and sufficiency and the count.

For the closed formula, the formally all-diagonal comb with duplicated deepest position sums to 2^n. Crossing class j changes its sum by subtracting
  Delta_j=2^(n-j)+2^(n-h-j)-2^(p-j)-2^(q-j)
         =A*2^(h-j).
Let J subset {1,...,r} include r, with other members precisely the crossed classes. Then e=2^n-A*k where k=sum_{j in J}2^(h-j), giving d=A*k-1. Its valuation is h-r. Every integer k in [1,2^h-1] has a unique such representation. QED.

**Additional inverse restrictions.** If c divides n and its restriction is also inverse, its normalized rotation index is zero modulo c: it is zero modulo gcd(a,c) and gcd(b,c), whose lcm is c. Therefore (2^c-1)|A*k, equivalently K_c|k where K_c=(2^c-1)/gcd(A,2^c-1). For a list of c's let K=lcm(K_c). This odd K leaves at most floor((2^h-1)/K) arithmetic candidates; if K>2^h-1 the whole band is empty. Otherwise v2(k)<=floor(log2((2^h-1)/K)), hence a stronger lower bound for w. This reasoning also applies to the multiplicative inverse of any qualifying exponent, by differential-uniformity invariance under permutation inversion.

## Consequences using previously established finite classifications

Use the propagation argument in CONNECTED-SUBFIELDS.md: an inverse-only degree forces inverse restriction at a completely classified classical degree with overlap at least six. The applications below are conditional only on the already established ordinary finite classifications, not on the universal conjecture.

- n=96: a=32,b=48,h=16. The unique w=18 chart element is d=39614685720041835371723489279; it has residue -1 mod 2^48-1 and -2^32 mod 2^48+1. This is an outer-Frobenius/dyadic class already excluded by the degree96 closure (84ee5771); thus a noninverse qualifying exponent has w>=19, improving 18.
- n=120: a=40,b=60,h=20, extra c=24. Degree40 forces degree60 via overlap20, and 24 is inverse-only. K=241, max valuation 12, so w>=29 instead of 22. Exactly 4350 chart members are units satisfying these inverse restrictions (not necessarily four-uniform).
- n=240: a=48,b=60,h=12, extra c=40. K=61681>4095, so w>=26 instead of 14.
- n=336: a=42,b=48,h=6, extra c=28 (forced via 42). K=3277>63, so w>=14 instead of 8.
- n=480: a=32,b=60,h=4, extra c=48,40; 60 is forced via 48. K=970409964001>15, so w>=10.

These bounds concern noninverse qualifying exponents and their multiplicative inverses, not all exponents and not all dimensions. The arithmetic chart itself holds for every incomparable pair.

## Reproduction

Independent local enumerations checked 2,721,653 bit subsets for eight small divisor pairs (2,3),(3,4),(3,5),(4,6),(4,10),(6,8),(6,9),(8,12), including all weights in the claimed band; all counts matched. A separate chart enumerator checked 1,123,473 integers across fifteen pairs, including the exact residue, weight, unit and extra-inverse tests. The full Python audit and raw degree30 verdict are retained in the accompanying reproducibility archive. No new Lean verification of the combinatorial theorem is claimed.
