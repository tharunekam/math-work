# Aggregate quartic count Gram completion for the cubic Sidon model

Status: complete ordinary argument, independently reviewed by /root in this session; not Lean checked.

## Theorem and scope

Use the conditional-PSD cubic construction with K=65536, integer t>=64 divisible by4, r=Kt, B=tr(r-1/2), n=tB, k=tr, and p=r/B. Let L be its rational Boolean moment functional through degree3, and let P_d=sum_{i=0}^{n-1-d}X_iX_{i+d}, 1<=d<n. Put R_d=L(P_d).

There is a rational PSD Gram matrix for the ABSTRACT list 1, X_0,...,X_{n-1}, P_1,...,P_{n-1} which preserves the prescribed constant/linear block and every X_i-versus-P_d entry, has count diagonal L(P_d^2)=R_d, and respects the fixed total counts sum X_i=k and sum P_d=k(k-1)/2. No claim is made about preserving additional off-diagonal count-product identities, including ones already determined by cubic moments.

This is an aggregate Gram completion only. It does not assert nonnegativity of the newly assigned entries L(P_dP_e), nonnegative Boolean atoms for the counts, consistency with all polynomial identities among the counts, or realization by one common fourth-moment array on sites. It does not construct a degree4 Sidon moment functional or solve Erdős30. Full pair-indexed PSD, any required nonnegative quartic monomials, shared-three-pairing identities, and AP-containing fourth-moment zeros remain separate obligations.

## 1. Inputs and provenance

The genuine baseline selects r sites independently from each block of a uniformly shifted cyclic partition into t blocks of size B. Its singletons are p and its covariance is C. Its pair moments are

w_ij=p^2-a K_ij,  a=p(1-p)/(B-1),
K_ij=max(1-s(i,j)/B,0),

where s is cyclic distance. The cubic repair is Delta=-u+RLu, with u supported on ordinary AP triples, vanishing pair margins for Delta, and

||u||_infinity<=2p^3,
||RLu||_infinity<=36p^3/(n-4).

The earlier conditional-PSD note proves

p^2/2<=w_ij<=p^2,
R_d<=1-q,  q>=tp/4>=16p,
C >= [p/(256t^2)] I on the zero-sum subspace.

The covariance gap follows directly from the block law: its variance is a times the triangular-kernel graph energy, whose zero-sum gap is at least B/(128t^2), and aB>=p/2. Hence ker(C) consists exactly of constant vectors.

The pair-to-triple operator and AP bounds originate in the w03 note at commit cca9aa9d375a525ff328352cd354278e44b1c695, path research/math-fleet/workers/w03/runs/20261203T1403Z-erdos30/upper/linear-third-moment-countermodel.md, blob1e06e4ad55f49f51d716210b5f437b4845235ac2. The modified baseline, slack, and conditional PSD estimates are proved in ../conditional-psd-third-moment-barrier.md.

## 2. Exact genuine-baseline covariance

Fix d and put m=n-d. Let f_d be the degree vector of the ordinary distance-d graph. For a block partition P, let h_{P,d} count only its edges contained in one block. These degree vectors have entries between0 and2, so

||f_d||_2^2<=4m,  ||h_{P,d}||_2^2<=4m.

Let C_P be the covariance before averaging the partition shift. Every block is aB times the orthogonal projection off block constants. Thus ||C_P||_operator<=aB and C=E_P C_P. The latter equality uses the constant conditional singleton means p.

For an inside-block edge statistic H with degree vector h,

Cov_P(X,H)=[(r-1)/(B-2)] C_P h.

Indeed, put f_2=r(r-1)/(B(B-1)) and f_3=(r)_3/(B)_3. An endpoint contributes f_2(1-p), while a nonendpoint contributes

f_3-p f_2=-2(1-p)f_2/(B-2).

At a site of degree h_z in a block containing E edges, the covariance is therefore

f_2(1-p)[B h_z-2E]/(B-2),

which is the displayed multiple of C_P h. Cross-block edges contribute p times the relevant covariance with their endpoint indicators.

The genuine baseline vector b_d^0=Cov(X,P_d) consequently satisfies exactly

b_d^0=p C f_d+delta E_P[C_P h_{P,d}],
delta=(r-1)/(B-2)-p=(2p-1)/(B-2).

## 3. Baseline Schur energy

For zero-sum b write ||b||_{C+}^2=b^T C+ b. If g=E_P[C_P h_P], then

g^T C+ g<=E_P[h_P^T C_P h_P].

To prove this, average
2x^T C_P h_P-x^T C_P x<=h_P^T C_P h_P
and maximize over x. The range condition holds because each C_P kills constants and C is strictly positive on their orthogonal complement.

Thus

||b_d^0||_{C+}<=2(p+|delta|)sqrt(aB m).

Since B>=16 and r>=32,

aB<=(16/15)p,
|delta|/p<=B/[r(B-2)]<=2/r<=1/16.

It follows that

E_0=(b_d^0)^T C+ b_d^0
<=(289/60)m p^3
<=(289/30)p R_d,

using R_d=m w_d>=m p^2/2.

## 4. The repaired cubic data pass every individual count Schur test

Let b_d^Delta(z)=sum_{i:z not in {i,i+d}}Delta_{z,i,i+d}. Its coordinates sum tozero because Delta has zero pair margins.

The u contribution is supported on at most3m sites, because each distance-d edge has at mostthree AP completions. At a fixed site there are at mostthree such triples, so each coordinate is bounded by6p^3 and its squared norm is at most108m p^6.

The RLu contribution has each coordinate bounded by36m p^3/(n-4). Since m<=n and n>=40, its squared norm is bounded by

1296 n m^2 p^6/(n-4)^2<=1600m p^6.

Therefore

||b_d^Delta||_2^2<=3416m p^6<=3600m p^6.

The covariance gap gives

E_Delta=(b_d^Delta)^T C+ b_d^Delta
<=921600m p^5t^2
<=1843200p^3t^2 R_d
<=p R_d/16.

The final step requires p^2t^2<=1/29491200. Here p^2t^2=1/(r-1/2)^2 and r>=65536*64=4194304, so this holds with ample margin.

For b_d=b_d^0+b_d^Delta, the triangle inequality in the Schur norm gives

b_d^T C+ b_d
<=(17/5+1/4)^2p R_d
=(5329/400)p R_d
<16p R_d
<=R_d(1-R_d).

Thus every individual Gram block {1, all X_i, P_d} can be PSD with the required quartic diagonal L(P_d^2)=R_d. Collision zeros in a genuine degree4 extension would force exactly that diagonal.

## 5. Simultaneous aggregate completion

Let T have columns b_d and put Q=T^T C+ T. Each column has zero sum. Also T1=0: since sum_d P_d=(Z^2-Z)/2, the cubic fixed-cardinality identities give

L[X_z sum_d P_d]=[k(k-1)/2]L(X_z).

Define v_d=R_d(1-R_d)-Q_dd. The previous bounds imply

(1071/400)p R_d<=v_d<=1/4.

For n/4<=d<=n/2, R_d>=np^2/4>=1/4, because np^2=r/(r-1/2)>=1. Hence v_d>=p/2 on at least n/4 indices. Therefore

S=sum_d v_d>=k/8>=1/2>=2max_d v_d.

Construct a rational weighted graph with degrees v_d as follows. Partition a circle of circumference S into consecutive half-open intervals I_d of lengths v_d. Let w_de be the length of points in I_d whose antipodes lie in I_e. The antipodal map is a length-preserving involution, so w_de=w_ed>=0 and sum_e w_de=v_d. Since each interval has length at most S/2, w_dd=0. All endpoints and intersection lengths are rational.

The weighted Laplacian E, with diagonal v and off-diagonal entries -w_de, is rational and PSD, and E1=0. Put D=Q+E. Then the block covariance matrix

C, T;
T^T, D

is PSD by the Schur identity CC+T=T. Its count diagonal is R_d(1-R_d), and D1=0. Add the outer product of the mean vector (p,...,p,R_1,...,R_{n-1}) and adjoin the constant coordinate to obtain the claimed Gram matrix.

Rationality of the pseudoinverse follows from

C+=(C+J/n)^(-1)-J/n,

where J is the all-ones matrix and ker(C) is exactly the constants.

## 6. Remaining quartic obligations

This closes the route using only the literal-conditioned cubic PSD families plus the aggregate linear/count Gram block with its forced diagonal and fixed-total kernels.

The Laplacian construction does not assert nonnegativity of D_de+R_dR_e or nonnegative count Boolean atoms. It does not even prescribe all off-diagonal count products which reduce to cubics. For example, for n>=4,

P_(n-1) P_(n-2) = X_0 X_(n-2) X_(n-1) + X_0 X_1 X_(n-1).

The right side is already fixed by the cubic functional, but the arbitrary Laplacian completion need not assign that value. Such additional count-product identities are separate compatibility constraints. The completion also does not ensure that each four-site support receives the same value in all three pairings. AP-containing supports and ordinary sum/difference collisions impose further zeros, and the full PSD matrix includes every individual pair monomial.

Those obligations remain open here. The construction yields no improved upper bound for actual Sidon sets and no full-root Lean proof.

