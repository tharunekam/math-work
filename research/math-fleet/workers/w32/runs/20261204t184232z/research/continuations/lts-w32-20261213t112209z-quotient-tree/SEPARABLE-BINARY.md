# Strong binary max-convolution and unpadded separated-prime obstruction

RESEARCH_ONLY. Exact target Erdos661.erdos_661 remains open. The theorem below improves QUOTIENT-TREES.md from a very small power gain to exponent 7/9 for a separable four-digit alphabet. It excludes even unpadded high-rate constructions using distinct, widely separated prime blocks at near-minimal product height.

## 1. Binary weighted max-convolution

Let beta=7/9. For any nonnegative weights a,b,c,d,

    max(ac,bd)^beta + (ad)^beta + (bc)^beta
      >= ((a+b)(c+d))^beta.                       (1)

Proof. By continuity it suffices to take all four weights positive. Exchange a,b and c,d simultaneously if needed to ensure ac>=bd. Divide by (ac)^beta and put u=b/a, v=d/c, so uv<=1. It remains to prove

    F(v)=1+u^beta+v^beta-(1+u)^beta(1+v)^beta >=0
        for 0<=v<=1/u.

For v>0 the sign of F'(v) is the sign of ((1+v)/v)^(1-beta)-(1+u)^beta. This decreases strictly in v; F increases then decreases, or is monotone on the interval. Thus its minimum is at an endpoint. At v=0, concavity/subadditivity gives 1+u^beta >=(1+u)^beta. At v=1/u, multiply by u^beta; the required inequality is

    1+u^beta+u^(2beta) >= (1+u)^(2beta).

Put x=u^(1/9). Raising to power 9 reduces this to the polynomial inequality

    P(x)=(1+x^7+x^14)^9-(1+x^9)^14 >=0, x>=0.

Here is an exact finite certificate rather than a numerical plot. Write P(x)=sum_(j=0)^126 c_j x^j with
    c_j=sum_(a,b>=0,a+b<=9,7a+14b=j) binom(9,a)binom(9-a,b)
          - sum_(0<=a<=14,9a=j) binom(14,a).
The coefficients are reciprocal (c_j=c_(126-j)). Set d_i=sum_(j=i)^126 c_j binom(j,i). The two independent integer algorithms in separable.py and separable.js verify that d_0,...,d_119 are all strictly positive, d_120,...,d_126 all zero, d_0=3299 and d_119=9. The complete integer lists c,d are committed in separable-python.json, which is byte-identical to the canonical JS output. Thus P(1+t)=sum d_i t^i>=0 for t>=0. For 0<x<1, reciprocity gives P(x)=x^126 P(1/x)>=0; at x=0 both terms equal 1. This checks all real x>=0, not just sampled values. This establishes (1).

For a simpler auxiliary exponent beta=3/4 the endpoint polynomial even has the short exact identity
    (1+x^3+x^6)^2-(1+x^4)^3
       = x^3 (2x^2-3x+2)(x^4-x^2+1),
nonnegative for x>=0 by completing squares. The sharper 7/9 certificate is needed below.

For binary weights on {0,1}, max-convolution of their difference residues in the integer difference set {-1,0,1} is exactly the left side of (1). For arbitrary two-element supports in an odd prime field the same bound holds: if all four differences are distinct, the sum is (a^beta+b^beta)(c^beta+d^beta) and concavity suffices. Otherwise there is at most one repeated difference class, because two different collisions would require an additive element of order 2. Reorder the two supports so the repeated class corresponds to (a,c),(b,d), then apply (1).

## 2. Separable four-digit weights

Take p>=11 and D={0,1,3,4} in F_p, represented as i+3j with i,j in {0,1}. The nine signed differences (i-i')+3(j-j') for i-i',j-j' in {-1,0,1} are exactly the integers -4,...,4 and are distinct modulo p.

For arbitrary nonnegative weights x_(ij),y_(i'j') on D, let X_j=sum_i x_(ij), Y_j'=sum_i' y_(i'j'). For each outer difference e=j-j', the sum over the three inner differences of maxima over all matching pairs of flags is at least the maximum over j-j'=e of the inner sum for that fixed pair. By (1) this is >= max_(j-j'=e) (X_j Y_j')^beta. Sum over e and apply (1) again. Therefore the full four-digit weighted max-convolution satisfies the same inequality with exponent 7/9, for arbitrary coupled quotas. This also holds for any two translates of a common unit multiple of D; the nine difference residues are still distinct and only their common offset changes. Weights may vanish.

## 3. Actual coordinate sets and global consequence

Use the delayed-alphabet construction in QUOTIENT-TREES.md, but choose the buffered coefficient v_j so gamma_j v_j=3 mod h_(j-1), and use split primes p_j>=13 throughout. The effective internal D_j residues are now {0,1,3,4}. Top anchor is singleton, next effective leading free digit is binary, final leaf occupancy is at most eight. Every original word still evaluates injectively, both colors have 4^k points, and the colors are disjoint modulo h_k. For arbitrary balanced submasks of size n use the actual quotient-tree induction with the strong local bound (1) and its four-digit extension instead of the small exponent in (1) of QUOTIENT-TREES.md. No bad-node loss is needed because the effective supports are translates of the same unit-scaled separable D, or a binary subset.

Consequently, if X bounds all positive mixed squared labels, then

    |A-B| >= n^(14/9)/8^(5/9),
    K >= n^(14/9)/(4*8^(5/9)*max_(1<=L<=X) tau(L)).       (2)

Here A,B denote the actual submasks, not formal words. Peeling uses only distinct residue differences; equal-residue translates may overlap arbitrarily and are never added together. Terminal fixed-pin cardinality supplies the factor 8. For the full masks the nine separated difference residues at each internal position give an additional exact difference-vector product in some cases, but we do not need or assume that for (2).

The bound on the maximal divisor function needed at growing height is elementary. Write Y=log X/(log log X)^3. For primes p<=Y in L<=X, the total log(a_p+1) is at most Y log(1+log X/log 2)=o(log X/log log X). For p>Y, a_p+1<=2^a_p and sum a_p<=log X/log Y. Hence uniformly
    log tau(L) <= (log 2+o(1)) log X/log log X.
No uniform asymptotic in a quadratic form is required.

Suppose log P <= (c+o(1)) k log k, log p_max=O(log k), and n>=4^(theta*k) for fixed theta>0. The earlier coordinate radius bound R<=sqrt(P)(1+k(2+p_max^(3/2))) gives log X <=(c+o(1))k log k for X=4R^2. Thus (2) gives

    log(K/n) >= ((10 theta/9-c) log 2+o(1)) k.

In particular every theta>9/10 is excluded at c=1; for the full masks K/n grows at least exp((log 2/9+o(1))k). This is strictly stronger than the slowly growing or padded denominator obstruction for this family.

Explicitly, by the classical prime number theorem in the progression 1 mod 4, choose all split primes in successive blocks [Y_j,Y_j^2], with Y_(j+1)>Y_j^2 by any desired multiplicative factor. The number in the newest block is asymptotic to Y_j^2/(4 log Y_j), so at block endpoints k=(1+o(1))Y_j^2/(4 log Y_j) (choose Y_j sufficiently large relative to all preceding counts). In particular log p_max <=(1+o(1))log k and log P <=(1+o(1))k log k. Partial summation of the same PNT-AP gives sum_(p in block) log p/p asymptotic to (1/2)log Y_j. The product P uses distinct primes, with no padding or repeated-prime dilution; physical radius R/P tends to zero. Formula (2) excludes all the stated high-rate balanced submasks at these checkpoints. It does NOT exclude all smaller masks, arbitrary nonseparable digits, or the root.

## 4. Finite exact evidence and scope

Five radix lists and two buffered targets (2 or 3), 10 configurations including two previously tested controls. Separate Python direct-product and JS iterative-weight constructions enumerate all 4,464,640 mixed edges per implementation. The complete canonical output including coefficient lists, vector and scalar palettes, gcd, pinned summaries and quotient trees is byte-identical. All ten configurations are primitive and subperiod. The target-3 lists with p=17 repeated have K=6314 (n=256) and K=56657 (n=1024); the unpadded separated list with p=17,101,2917,1008017,100120037 has K=59049 (n=1024), every pin injective. These are actual mixed distances and emphatically not improvements on the checkerboard scale. The finite weighted masses are small, the unbounded-mass statement is the separate ordinary proof. The target-2 controls do not have the strong separation guarantee; no claim of optimality is made.

Review: checked derivative sign, endpoints, reciprocal degree 126 (actual degree 119), the distinct nine differences for p>=11, nonuniform quota induction, and the constants in the divisor-rate comparison. Coefficient positivity is an exact finite arithmetic certificate with two implementations, not full Lean kernel verification; SeparableBinary.lean stages algebraic interfaces and the polynomial positivity certificate for later scoped compilation. Mathematical review and both implementations are by the same worker. No external independent review, no official root checker, no accepted root or publication.
