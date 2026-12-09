# Exact physical transfer cuts: safety through rank twelve

Independent mathematical support for MO-364725, extending the transfer-rank-five checkpoint at `9b43918fc2b1b836506e0b12c88e5d7200d60338` (which gave safety through rank eight). No ownership of the registered root, no Lean acceptance, and no claim of a unit integral basis. The original branch and registry are unchanged.

## Determinant lemma

Let B be an invertible n-square integer matrix with entries and all 2-minors in {0,1,-1}. Set a=rank(B mod 2), b=rank(B mod 3). Then a+b>=n for n<=12; also for n=13 when a=4.

Two nonzero rows having the same support agree up to global sign: every 2-minor formed with a fixed shared coordinate and any other shared coordinate has even determinant and must vanish. Thus the binary reductions of the independent rows are distinct nonzero vectors, so 2^a-1>=n. The same holds for columns. Sizes 1 and 2 follow immediately.

Choose a maximum-support row of weight r, and pivot on any of its r nonzero entries, eliminating the rest of the pivot column. The remaining (n-1)-square C has entries in {0,1,-1} because they are signed 2-minors of B; |det C|=|det B|. For another row of weight s<=r and overlap c with the pivot row, the new row weight is s if the pivot column was absent and r+s-2c if it was present. In the latter case the support is the symmetric difference: on a shared coordinate the two signed products agree by the 2-minor hypothesis. Averaging over the r pivot columns gives s+c-2c^2/r. Since s<=r, completing the square bounds this by 9r/8. Since s<=n-r+c, completing the square also bounds it by n-r/2. There is therefore a pivot with mean squared row norm of C at most H_n=max_{1<=r<=n} min(9r/8,n-r/2). Hadamard and AM-GM give |det B|^2<=H_n^(n-1).

If a+b<n, Smith normal form implies |det B|>=2^(n-a)*3^(n-b)>=2^(n-a)*3^(a+1), a quantity increasing with a. For 3<=n<=11 use a>=ceil(log2(n+1)); the exact squared inequalities below contradict this divisor bound. For n=12 and a>=5, H_12=8 (split r<=7 and r>=8), and 8^11=8589934592<93312^2=8707129344.

### The remaining binary rank-four case

For n=12 or 13 and a=4, factor B mod 2 as x_i dot y_j over F_2^4, with n distinct nonzero row labels and n distinct nonzero column labels. Pivot on x_i dot y_j=1. Each other projected row x'_k=x_k+(x_k dot y_j)x_i is nonzero, belongs to the 3-dimensional hyperplane H annihilated by y_j, and has at most two preimages. The integral Schur complement has exactly the support of x'_k dot y_l for l!=j.

For each omitted nonzero column label y, restriction of dot y to H is nonzero (y!=y_j); its kernel has three nonzero vectors. At most six projected rows have zero dot product with y, so at least n-7 have dot product one. Each x'_k has dot product one with eight of the full fifteen nonzero column labels, and zero with the pivot column. The total squared row norm of the Schur complement is at most 8(n-1)-(15-n)(n-7). Hadamard and AM-GM yield |det B|^2<=[8-(15-n)(n-7)/(n-1)]^(n-1). For n=12 this mean bound is 73/11 and the divisor under a+b<n is at least 62208. For n=13 the mean bound is 7 and the divisor is at least 124416. Both squared comparisons contradict failure.

## Application to the true exact physical pair

Let A,D be literal restrictions of consecutive signed simplex boundary maps on the same middle labels with im D=ker A over Z. Partition those labels into U,V and write L_U=im A_U, L_V=im A_V, L=im A, W=L_U intersect L_V. N=A_U D_U has image W: AD=0 proves inclusion and a difference of integral representations of a vector in W is a kernel vector, hence an integral D-image. Its U restriction gives the representation by N.

For a fixed lower and upper face the two possible middle terms have opposite signed products. AD=0 makes the restricted sum zero, so N has entries in {0,1,-1}. Any 2-minor with a zero entry has magnitude at most one. If its four entries are nonzero, the distinct upper faces share exactly one intermediate face T containing both lower faces (intersection size is at most the middle grade, and union of the two lower faces is at least that size). Nonzero transfers require both possible middle terms to be retained and precisely one to lie in U. The rectangle is the outer product A[r,T]D[T,h] multiplied by the common sign determined by T's side, so the minor vanishes.

Set w=rank W and a_p=rank(N mod p) in ambient coordinates. Select a nonsingular w-square of N (w=0 is trivial). The lemma proves a_2+a_3>=w if w<=12, also if w=13 and a_2=4.

In the notation of the prior two-prime cut, r=rank L, u=rank L_U, v=rank L_V, w=u+v-r. Let b,c be the dimensions of the images of L_U in L/2L and L_V in L/3L. The isomorphism L/L_U ~= L_V/W gives u-b=w-rank_F2(image of W in L_V/2L_V); analogously v-c=w-rank_F3(image of W in L_U/3L_U). Those intrinsic ranks dominate a_2,a_3 because ambient reduction of N factors through the corresponding side lattice modulo p. Consequently b+c>=r-w+a_2+a_3>=r. A failed binary/ternary matroid-intersection cut needs w>=13, and if w=13 then a_2>=5. If every partition satisfies the safe condition, matroid intersection supplies a common binary/ternary basis. Such a basis need not have determinant +/-1: other primes may divide its index. This does not prove the original extension, nor does it assume initially full charts exist without the earlier layer condition.

## Exact replay

Python 3.13.5, command `python verify.py`, exit 0. The actual full independent replay also checked 910 representative rank-four 12-square binary supports (69888 nonzero pivots) and 105 representative 13-square supports (9464 pivots), with maximum residual weights 73 and 84 respectively. For completeness the analytic proof's determinant inequalities can be replayed by this standalone exact arithmetic snippet:

```python
from fractions import Fraction as Q
def H(n):
    return max(min(Q(9*r,8), Q(2*n-r,2)) for r in range(1,n+1))
def check(n,a,h):
    assert h**(n-1) < (2**(n-a)*3**(a+1))**2
for n in range(3,12):
    check(n,n.bit_length(),H(n))
check(12,5,H(12))
for n in (12,13):
    check(n,4,Q(8*(n-1)-(15-n)*(n-7),n-1))
```

Local full proof SHA256 d13dd0783ab1e88fb6c682d440798a2fbb31b36658afc2598359796d09b69054; full replay script SHA256 7d22c1705ccc4b0c7bfb8ce3b8ec7493abac06d2c2ccf28f9fa7a7a79c61ec8e; replay output SHA256 71a863a951810cf504d3d9c212179e4426d52f40f0b0552b6bdf4e039d14e397. This concise remote proof is a separate presentation of the same argument.

Prior pinned milestones consulted: 84333f09e8ed2edbd323e69c974ea834efdc4138 (sharp arbitrary-restriction counterexample, historical strict Lean 47540822662), 0744ecae5b854363f8b45174c57aadcacc31abf2 (all-grade exact rank fifteen), 8c4613758169299773c8d467134efbb1446bcadc and 804ecfa93d5ad625b83a589999bf5a7de533caa3 (grade-specific rank sixteen), eff3fa89e0637cbcaf576640b0dc51ddb7d6cc5e (initial marked layer characterization, historical strict Lean 47538492985). This proof is not a stock-checked registered step or READY_FOR_PUBLISH packet.
