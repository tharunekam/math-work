# Exact off-difference bound and a stability obstruction

Status: rigorous paper arguments and exact finite replay; Lean formalization of the universal bound is in progress. Nothing here proves the root asymptotic.

## Exact universal bound R4(t) <= 2m-2

Let A be a nonempty integer B3 set, m=|A|, t∉A-A, and R=R4(t). Define ordered marginals α,β as in RESEARCH_REPRESENTATIONS.md. Each is at most 2, each sums to R, and
tR = 2 Σ x(α(x)-β(x)).
Also t≠0, because A is nonempty and 0∈A-A.

The initial bound is R≤2m. If R=2m then both marginals equal 2 everywhere, forcing tR=0, impossible.

Suppose R=2m-1. Exactly one α-fiber has size one, say at a. Choose its unique tuple (a,b,c,d). Swapping c,d preserves that fiber, hence c=d. If b≠a, swapping a,b gives a representation in the b-fiber. Signed-triple uniqueness fixes its repeated negative pair {c,c} and its other positive entry a, so that b-fiber also has size one, contradicting uniqueness. Therefore b=a.

The tuple is (a,a,c,c), with t=2(a-c). Signed uniqueness also makes β(c)=1, so c is β's unique deficit.
All other marginal values equal 2. Consequently
tR = 2(c-a) = -t.
Thus t(R+1)=0, impossible. We conclude R≤2m-2.

For an empty A, the natural-number form R≤max(2m-2,0) holds immediately. No interval diameter assumption is needed for this exact finite correction.

The repeated-pair case is essential. For A={0,100,102,203}, t=1, the bound is an equality R4(1)=6. Its two unordered representations are
(0+203)-(100+102), with four orderings, and
(102+102)-(0+203), with two orderings.

## Why a near-maximal shift need not produce a long progression

The tempting implication “R4(t) near 2m forces a long step-t progression of complementary pair sums” is false. The following family attains 2m-2 while the entire step-one graph on 2A has only isolated edges.

For k≥3, set B=20k, C=B^(k+1),
y_0=0, y_k=-k, y_j=B^j for 1≤j<k,
and z_i=C-y_(i-1)-y_i-(i-1) for 1≤i≤k.
Take A={y_0,...,y_k,z_1,...,z_k}. It has 2k+1 elements.

### B3 proof by a cycle incidence matrix

Use the cycle with vertices 0,...,k-1, with edge i joining i-1 to i modulo k. Let E be its unoriented incidence matrix.

In a three-sum equality, the large C coefficient first fixes the number r of z entries on each side. Let c_i be the difference of z multiplicities, and let d_j be the difference of y multiplicities, with y_0 and y_k combined into vertex 0.

Reduction modulo B followed by successive coefficient comparison gives d=Ec. We also have Σc=Σd=0 and
Σ i c_i ≡ 0 (mod k).
The last congruence follows from the constant residue -(i-1) of z_i and the residue -k of y_k.
Positive mass(c)≤r and positive mass(d)≤3-r.

If r=1, c is zero or e_i-e_j. The index congruence forces c=0.
If r=2, d is zero or e_u-e_v. Weighted incidence gives
Σ j d_j ≡ 2Σ i c_i ≡0 (mod k),
so d=0.
If r=3, d=0 directly.
For r=0, base coefficients and the constant contribution of y_k settle the equality directly.

For odd k, ker(E)=0. For even k, its vectors are alternating c_i=(-1)^i s.
A nonzero such vector with positive mass at most 3 can only have k=4 or 6 and |s|=1. Its index residue is k/2 modulo k, contradicting the required zero residue.
Thus c=d=0. The remaining exact constant equation fixes separately the counts of y_0 and y_k.

All digit comparisons are safe: constant differences have magnitude at most 6k<B; base coefficients have magnitude at most 6<B; C dominates the remaining terms. The element types have different base coefficient patterns, apart from y_0 and y_k, which differ by k. Thus A is a B3 set with 2k+1 distinct elements.

### Classification of differences one in 2A

For a pair-sum difference one, the same encoding fixes the common number r∈{0,1,2} of z entries and gives
d=Ec, Σc=0, and Σ i c_i≡-1 (mod k).
The case r=0 is impossible. If r=2, then d=0 and weighted incidence implies k divides 2, impossible for k≥3. Thus r=1.

Now c=e_i-e_j and j=i+1 modulo k. The exact constant equation selects the y_0 or y_k endpoint uniquely. The only unordered representations are
(y_(i-1)+z_i)-(y_(i+1)+z_(i+1))=1 for 1≤i<k,
and
(y_(k-1)+z_k)-(y_1+z_1)=1.

There are k such representations, each with four orderings:
R4(1)=4k=2|A|-2.
Comparison of base coefficients also gives 1∉A-A.

Their positive pair sums are P_i=C-y_i-(i-1), and their negative pair sums are P_i-1.
All 2k values are distinct. Equivalently, B2 uniqueness distinguishes their distinct yz-pair supports.
Hence the graph on 2A with edges between sums differing by one has exactly k isolated edges.

### Scope

These sets have exponentially growing diameter. They do not refute a dense-set stability statement or the Erdős 241 conjecture.
They rule out a universal single-shift progression argument. A useful next result must use simultaneous shifts or an explicit density hypothesis.

## Exact replay

validation/sharp-r4-replay.py checks the strengthened bound for every B3 subset of {0,...,12}, checks the even four-element equality witness, and verifies B3, R4(1)=2m-2, and isolated step-one edges for the cycle family k=3,...,12.
The receipt uses exact integers. It is finite validation only, not a formal proof of the infinite construction.
