# A globally parity-balanced conditional-PSD cubic countermodel

Status: complete ordinary argument, not Lean checked. This is a stronger cubic barrier, not a quartic extension and not a proof of Erdos30.

## Parameters and genuine law

Take K=2^20, integer t>=64 divisible by4, r=Kt, B=tr(r-1/2), n=tB, k=tr, p=r/B, a=p(1-p)/(B-1), m=B/2, N=n/2. All block and parity populations are integral; B is divisible by8. In particular p<=1/32 and all size inequalities used below hold.

Choose a uniformly shifted cyclic partition into t blocks of B sites. Write s_i=(-1)^i. Put nu=B^2 a/4=r(B-r)/(4(B-1)). Let q=floor(sqrt(nu)) and theta=(nu-q^2)/(2q+1). With probability1-theta choose amplitude q and with probability theta choose amplitude q+1. Independently choose uniformly t/2 blocks to carry a plus sign and t/2 a minus sign, and set Y_j to that signed amplitude.

Then sum_jY_j=0, EY_j=0, EY_j^2=nu, EY_jY_l=-nu/(t-1) for j!=l, and all odd joint moments vanish. The law is finite and rational. Since nu<=r/4 and r>=64, q+2<=r/8.

In block j choose uniformly and independently r/2+Y_j even sites and r/2-Y_j odd sites, from its m sites of each parity. Every chosen set has k total sites and exactly k/2 sites of each parity.

The single moment is p. Every pair in one block has covariance exactly-a: both
E[(r/2+Y)(r/2+Y-1)]/[m(m-1)] and E[(r/2+Y)(r/2-Y)]/m^2 equal p^2-a. Across different blocks the covariance is -s_i s_j a/(t-1).

Let K_ij be the triangular same-block probability kernel, including K_ii=1. After averaging shifts,

w'_ij=p^2-aK_ij-s_i s_j a(1-K_ij)/(t-1).

If C=a(BI-K) is the old uniform-r-per-block covariance, then

C'=C-a/(t-1)(ss^T-D_s K D_s).

The kernel K is positive semidefinite, K1=B1, and Ks=0 because every block has equal parity populations. Hence C'1=C's=0 and, on {1,s} perpendicular,

C'=C+a D_s K D_s/(t-1) >= C.

The old graph-gap bound gives C>=p/(256t^2) on 1 perpendicular, so ker C'=span{1,s} and C' has at least the same gap on their joint orthogonal complement.

All genuine distinct triples lie in [p^3/8,2p^3]. Indeed, conditional on Y, every color-block count is at most5r/8, so each sequential selection factor is at most5p/4. It is at least p/2 for up to three sites since the count minus2 is at least r/4. Products and averaging preserve these bounds.

## Difference-cap slack

For the old pair moments w_d=p^2-aK_d, write R_d=(n-d)w_d and R0=tr(r-1)/(B-1). For d<=B,

R_d=R0+[ta-(p^2-a)]d-ad^2/B,

whose linear coefficient is nonpositive. For d>=B, R_d<=(n-B)p^2<=R0. Thus R_d<=1-q0 with q0=(tr/2-1)/(B-1)>=tp/4>=16p.

The parity-balanced change is at most a/(t-1) per pair. Since aB<=(16/15)p and t/(t-1)<=64/63,

n a/(t-1)<=1024p/945<9p/8.

Consequently R'_d=(n-d)w'_d<=1-14p. Also p^2/2<=w'_ij<=2p^2, using a/p^2<=16/(15r).

## A color-refined right inverse for cubic margins

Split triples into AAA, AAB, ABB, BBB by site parity. The refined margin map records separately the sum over each color of the third vertex. These four components are independent.

For AAA or BBB use the ordinary triple-to-pair right inverse on N sites:

(Rb)_ijk=(b_ij+b_ik+b_jk)/(N-4)
 -(s_i+s_j+s_k)/[(N-4)(N-3)]
 +2S/[(N-4)(N-3)(N-2)],

where s_i=sum_(j!=i)b_ij and S=sum_(i<j)b_ij. Its composition with the margin map is the identity.

For AAB, write a triple as u_(ab,z), a<b in A,z in B. Its margins beta_ab=sum_z u_(ab,z) and gamma_az=sum_(b!=a)u_(ab,z) satisfy sum_z gamma_az=sum_(b!=a)beta_ab. Put

s_a=sum_(b!=a)beta_ab,
delta_az=gamma_az-s_a/N,
D_z=sum_a delta_az.

Then

(R(beta,gamma))_(ab,z)
 =beta_ab/N+(delta_az+delta_bz)/(N-2)
  -D_z/[(N-1)(N-2)].

Summing over z returns beta because sum_zdelta_az=0. Summing over b returns gamma by the complete-graph zero-diagonal degree inverse. ABB is symmetric.

Let F be the AP triples and L the refined margin map. For AP-supported u, the pure-color estimate is ||RLu||_infinity<=18||u||_infinity/(N-4). In type AAB the B site is the AP midpoint, so each AA orAB pair has at most one compatible AP completion. If M=||u||_infinity, then |beta|,|gamma|<=M, |s_a|<=(N-1)M, |delta|<=(2-1/N)M, and |D_z|<=(2N-1)M. The displayed inverse therefore has sup bound7M/(N-2), dominated by the pure-color bound.

Set Q=P_F R L P_F and u=(I-Q)^(-1)P_F m_3. Since ||Q||<=18/(N-4)<1/2 and ||m_3||<=2p^3, ||u||<=4p^3. Define Delta=-u+RLu and y_3=m_3+Delta. Then LDelta=0, y_3=0 on APs, and

||RLu||_infinity<=72p^3/(N-4).

Outside APs, y_3 stays positive and below3p^3 because N is much larger than580. All data are rational. Keeping lower moments unchanged preserves both identities L[(Z_A-k/2)f]=L[(Z_B-k/2)f]=0 for every multilinear f of degree at most2.

The local three-bit probabilities are nonnegative: the 111 atom is y_3>=0; each110 atom is at least p^2/2-3p^3; each100 atom is at least p-4p^2; and the000 atom is at least1-3p-3p^3.

## Both conditional PSD forms

Fix z and b in {0,1}. Modulo X_z=b and the two fixed color counts, every affine linear f can be normalized to c+sum_(i!=z)v_i X_i with v_z=0 and separate zero sums over each site parity. The cubic color-cardinality identities make this normalization valid for both the genuine and repaired event-weighted squares.

Conditional on the partition, Y, and X_z=b, each remaining color block is a uniform subset of m or m-1 sites. Its selected count is at least3r/8 and its unselected count at least m/2; hence its complete-graph pair-energy variance coefficient is at least

(3r/8)(m/2)/m^3=3p/(4B)>=a/2.

The conditional distribution of the partition shift remains uniform because P(X_z=b) is independent of the shift.

On each parity circle there are N sites and block length m=B/2. The previous adjacent-chunk graph argument gives energy at least m/(128t^2) times the squared coefficient norm for zero-sum coefficients. Removing z loses at most one times that norm, so the color containing z retains m/(256t^2); the other color has at least this much. Thus total color energy is at least B/(512t^2)||v||^2.

Total variance and P(X_z=b)>=p give the genuine event-weighted square bound

L_0[1_(X_z=b)f^2]>=p^2/(2048t^2)||v||^2.

Here aB>=p/2 was used.

For the repair, the matrix with off-diagonal entries Delta_zij has at most three u-terms in each row, contributing at most12p^3. The RLu contribution to a row is at most(n-2)72p^3/(N-4). Together these are at most200p^3. The same absolute perturbation bound applies to X_z and1-X_z, since unconditioned quadratic moments did not change.

Finally,

1/(2048pt^2)=(K-1/(2t))/2048>511,

so both repaired conditional PSD forms retain a gap greater than300p^3 on the normalized coefficient space. Their exact kernel directions come from the two color counts and the conditioned site.

## Conditional difference caps

This part uses an exact third-cumulant calculation, recorded explicitly to avoid an unjustified independence assumption. For a fixed partition, write C^P for the genuine covariance. Within one block all moments through degree3 coincide with the old uniform-r-subset law, because that law's parity-count fluctuation has the same first three moments0,nu,0.

For three distinct sites, the central third moment is:

- 2a(1-2p)/(B-2) if all lie in one block;
- 2sigma*tau*a(1-2p)/[(t-1)(B-2)] if two lie in one block with equal site parity sigma and the third has parity tau in a different block;
- zero if the within-block pair has opposite parities, or all three blocks are different.

The two-block formula follows by expanding the falling-factorial polynomial in Y; all odd joint Y moments vanish.

For an ordinary difference d, let f_d be the degree vector of its edge graph. For distinct z,i,j,

Cov(X_z,X_iX_j)=p(C^P_zi+C^P_zj)+kappa_zij.

At an endpoint there is instead the additional term(1-2p)C^P_ij. Since f_d<=2, the positive entries of C^P are only its diagonal and opposite-parity cross-block entries, and n a/(t-1)<=9p/8, we get

p(C^P f_d)_z <= (2+9/4)p^2.

The at most two positive endpoint corrections total at most2a/(t-1)<=p^2/4. Summing the third cumulants contributes at most2n a/(B-2)<=p^2/4. Therefore, before and after averaging shifts,

Cov(X_z,P_d)<=19p^2/4<5p^2.

The AP repair changes this row sum by at most200p^3. Since R'_d<=1-14p and p<=1/32,

L[X_z P_d]
 <=pR'_d+5p^2+200p^3
 <=p-(14-5-200p)p^2
 <=p.

Every summand is nonnegative, and
1-p-R'_d+L[X_zP_d]>=13p>=0,
so the complementary conditional cap also holds.

## Surplus and quartic boundary

Here n=K^2t^4-(K/2)t^3 and k=Kt^2. Along the allowed t,

(k-sqrt(n))/n^(1/4) -> 1/(4sqrt(K))=1/4096.

Thus these strengthened cubic conditions still permit positive quarter-power surplus. The pair residual space appropriate to any future quartic extension must satisfy both Vf=0 and V D_pair-parity f=0. It splits into two same-color pair spaces with zero vertex degrees and an A-by-B matrix with zero row and column sums, of total dimension binom(n,2)-2n+1.

No quartic moments are assigned here. Shared four-support consistency, zero moments on every forbidden four-set, all color-refined fourth margins, and positivity of the full pair matrix remain unproved.

## Provenance

The earlier block graph estimates and uncolored cubic right inverse are recorded in ../conditional-psd-third-moment-barrier.md and the cited w03 source. The global balanced-sign law, color-refined inverse, and explicit cumulant/cap calculations above are the additional work in this packet. No full degree-four extension is asserted.
