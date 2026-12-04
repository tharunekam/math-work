# A variable-total pair law and exact fourth-moment tail decomposition

Status: ordinary construction and algebra, not Lean checked. The pair law, its covariance gap and difference caps, its genuine common-support moments, the matching of moments through degree3 under tail changes, and the three projector coefficients below are proved. The modified law's full repaired cubic and quartic PSD systems have not been claimed.

## 1. Parameters and integer support

Use K=2^20, t>=64 divisible by4, r=Kt, B=tr(r-1/2), n=tB, m=B/2, p=r/B, a=p(1-p)/(B-1). In particular r is divisible by8, B by8, and p<=1/32.

Let

sigma^2=r(1-p)/8,
nu=[B^2p(1-p)-sigma^2]/[4(B-1)].

Both are positive rational numbers, sigma^2<=r/8 and nu<=r/4.

Choose exchangeable vectors Z,Y on the t blocks, independently, with sums zero. Each is constructed from a uniformly balanced sign vector (t/2 plus and t/2 minus signs), multiplied by a nonnegative random amplitude.

For Z, take the two neighboring EVEN amplitudes 2q,2q+2 bracketing sqrt(sigma^2), with the unique rational mixture giving E amplitude^2=sigma^2. For Y, use neighboring integer amplitudes q',q'+1 bracketing sqrt(nu), again with the rational second-moment mixture.

Then Z is even-valued, Y integer-valued, both have zero means and all odd joint moments vanish, and

E Z_jZ_l=-sigma^2/(t-1), E Y_jY_l=-nu/(t-1) for j!=l.

The maximum Z amplitude is at most sqrt(r/8)+2, and the maximum Y amplitude at most sqrt(r)/2+1. Thus

|Z_j|/2+|Y_j| <=(3/4)sqrt(r)+2<=r/8

for r>=64. The color counts

C_(j,+)=(r+Z_j)/2+Y_j,
C_(j,-)=(r+Z_j)/2-Y_j

are integers in[3r/8,5r/8], hence valid counts in their m-site populations.

For a uniformly shifted cyclic B-block partition, independently choose uniform subsets of these counts in each color block. Every selected set has exactly k=tr sites and exactly k/2 of each parity.

## 2. Exact pair moments and a uniform covariance gap

Write s_i=(-1)^i and K_ij for the triangular same-block kernel, with diagonal1. Define

alpha=7a/8,
beta_0=sigma^2/[(t-1)B^2],
beta_s=4nu/[(t-1)B^2],
lambda=p(1-p)+alpha.

Within a block, all pairs, regardless of their parity pattern, have covariance-alpha. Indeed the same-color falling-factorial numerator uses variance sigma^2/4+nu, while the opposite-color numerator uses covariance sigma^2/4-nu; the defining equation for nu makes both results equal-alpha.

Across blocks, covariance equals-beta_0-beta_s s_i s_j. Consequently

w_ij=p^2-alpha K_ij-(beta_0+beta_s s_i s_j)(1-K_ij),

and the covariance matrix is

C''=lambda I-(alpha-beta_0)K-beta_0 J-beta_s ss^T+beta_s D_s K D_s.

Since K1=B1, Ks=0, and K is PSD, direct calculation gives C''1=C''s=0. Also alpha>=beta_0. On the joint perpendicular of1,s, use K<=BI to obtain

C''>= [lambda-(alpha-beta_0)B]I
     = n beta_0 I
     = t sigma^2/[(t-1)B] I
     >= p(1-p)I/8.

Thus its exact kernel is span{1,s}, and its gap on the remaining site space is of order p, uniformly in t.

## 3. Positive-surplus difference capacities are retained

First ignore the cross-block beta terms and put w_d^alpha=p^2-alpha K_d. The same monotonicity computation as for the fixed-block baseline gives

(n-d)w_d^alpha <=n(p^2-alpha).

Indeed alpha<=a makes the coefficient t alpha-(p^2-alpha) nonpositive on d<=B, and the old d>=B bound remains stronger than needed.

The old capacity slack q0 satisfies

q0/(tp)=(1/2-1/(tr))B/(B-1)>=7/16.

Since n a/8<=(2/15)tp, the modified within-block slack is

q_alpha=q0-na/8 >=73tp/240>=tp/4.

Moreover

n(beta_0+beta_s)<=[t/(t-1)](p/8+p)<=8p/7<2p.

Therefore every ordinary difference count still has mean at most1-14p. These are exact pair-level inequalities; no assertion about all modified conditional cubic caps is made here.

## 4. Tail changes with identical moments through degree3

There is a second valid pair of amplitude laws with the same vector moments through degree3.

For Z use amplitude A_Z=r/4, with probability sigma^2/A_Z^2, and amplitude0 otherwise. For Y use amplitude A_Y=r/8, with probability nu/A_Y^2, and0 otherwise. The probabilities lie in[0,1] because they are at most2/r and16/r. A_Z is even and A_Y integral. The color counts now lie in[r/4,3r/4], so remain valid. Z andY remain independent.

All joint vector moments through degree3 are the same as before: means vanish, covariance is determined by exchangeability and the zero sum, and odd joint moments vanish. Independence handles every mixed Z/Y moment of total degree at most3.

For any site set S, the genuine moment has the exact common-support formula

m_S=(1/B) sum_shifts E_(Z,Y)
       product_(j,c) (C_(j,c))_(|S intersect I_(j,c)|)
                      /(m)_(|S intersect I_(j,c)|),

where(a)_d is a falling factorial. For |S|<=3, the numerator is a polynomial of total degree at most3 in Z,Y, so the two amplitude laws give exactly the same site moments. For |S|=4 this formula supplies genuine, coherent four-index moments which may differ.

Both laws automatically satisfy, for each color C and every triple T,

sum_(x in C outside T)m_(T union{x})
 =(k/2-|T intersect C|)m_T.

The difference of their fourth moments therefore has zero color-refined third margins. These genuine baselines need not vanish on forbidden Sidon four-sets.

## 5. Exact one-population fourth-moment projector identity

Let m>=4 and choose a uniform R-subset of m sites, where R has any distribution supported on{0,...,m}. Consider two such laws with identical moments of R through degree3, and let Delta be the change in E R^4.

Let E be the unordered site-pair set, V its vertex/pair incidence matrix, and J_E the all-ones matrix on pairs. Define orthogonal projectors:

P0=J_E/binom(m,2),

P1= V^T(I-J_m/m)V/(m-2),

P2=I-P0-P1.

Their ranges are respectively the constant pair coefficients, the vertex-additive coefficients f_ij=u_i+u_j with sum u=0, and the vertex-balanced coefficients Vf=0. Their dimensions are1,m-1,m(m-3)/2.

For equal or intersecting pair vertices, the corresponding Gram entries depend only on moments through degree3 and therefore do not change. For disjoint pairs, the change equals Delta/(m)_4. Hence the full pair-Gram change is

Delta/(m)_4 * (J_E-V^T V+I).

The bracket is exactly the disjoint-pair adjacency matrix. Its eigenvalues on P0,P1,P2 are respectively(m-2)(m-3)/2, -(m-3), and1. Therefore the exact decomposition is

Delta * [
 P0/(2m(m-1))
 -P1/(m(m-1)(m-2))
 +P2/(m(m-1)(m-2)(m-3))
].

The trace change is zero, as it must be because pair diagonals are unchanged. For Delta>0 the gain is positive on constants and on the vertex-balanced space; the compensating negative part lies exactly in the vertex-additive space. No claim that the whole perturbation is PSD is being made.

Equivalently, conditional on R, the additive-pair eigenvalue is(R-1)^2 R(m-R)/[m(m-1)(m-2)], while the harmonic eigenvalue is(R)_2(m-R)_2/[(m)_2(m-2)_2]. Extracting the R^4 coefficient gives the same result.

## 6. Research boundary

The variable-total law eliminates a weak site covariance gap and permits exact changes of fourth moments while preserving all lower moments. Its common-support fourth moments and color margins are explicit.

The already reviewed nonnegative-quartic-extension.md constructs allowed-support fourth moments for the previous parity-cubic model. Transferring a suitable tail-adjusted baseline to a globally PSD allowed-support fourth extension still requires a proof. In particular, neither the one-population projector identity nor an unweighted arithmetic spectrum proves positivity of the complete pair Gram matrix.
