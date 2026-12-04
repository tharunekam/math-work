# A positive degree-four pair moment matrix with Sidon support and an n^(1/4) surplus

This is an ordinary mathematical proof, pending independent review and full Lean formalization. It constructs coherent multilinear moments through degree four for the specific relaxation below. The exact Erdős 30 theorem about actual Sidon sets remains open.

## 1. Statement

Let K=2^20 and t=2^(2j) for any integer j>=40. Set

r=Kt, B=tr(r-1/2), m=B/2, n=tB, N=n/2, p=r/B, k=tr.

There are moments y_S for subsets S of {0,...,n-1} of size at most four with the following properties.

- The moments of degrees zero, one, two and three are those of the previous repaired cubic model. In particular y_empty=1, y_i=p, and all AP triples have moment zero.
- Every forbidden four-set, meaning a four-set containing an ordinary three-term AP or an ordinary Sidon parallelogram, has moment zero. The three disjoint-pair entries for any four-set use the same y_S.
- The exact fixed-cardinality margins for each parity color hold through degree four. Every four-site Boolean atom is nonnegative.
- The matrix indexed by all squarefree monomials of degree at most two, with entry y_(A union B), is positive semidefinite. Its pair Schur complement on the color-balanced pair space H is strictly greater than p^2/(64r) times the identity.

Here H consists of unordered pair coefficients f with zero degree at each site separately toward each parity color. The site covariance has only the two fixed-color kernels. The remaining pair Schur kernels forced by the cardinality equations are the orthogonal complement of H.

The fixed size is k. Since sqrt(n)=t sqrt(r(r-1/2)), rationalization gives

k-sqrt(n)= (t/2)/[1+sqrt(1-1/(2r))] > t/4 > n^(1/4)/(4sqrt(K)).

Thus the explicit sequence has an n^(1/4)-scale surplus in this relaxation. The proof concerns the stated pair moment matrix and constraints. Stronger localizing systems require their own verification.

## 2. Prerequisites and notation

Use the moderated activated-transfer law with rho=1/64 from weighted-forbidden-fourth-comparison.md. It uses a uniformly shifted partition of n sites into t cyclic B-blocks, with each physical block split into its two parity populations of size m.

Let S0 be its genuine pair Schur complement. Let w_e be its genuine pair means, D_w=diag(w), and B_w=B_arith D_w, where B_arith records ordinary sum and difference labels. Let S_base be the previous support- and margin-repaired Schur form, before the additional spatial correction. The preceding weighted comparison proves

S_base >= S0 - B_w^T B_w - epsilon I,                        (1)

and, on H,

||B_w f||^2 <= <(D_w-gamma_d I)f,f>,
gamma_d=p^2/(16r)-4p^2/B,
gamma_d-epsilon > p^2/(32r) for t>=2^46.                    (2)

The epsilon in (1) includes the entire cubic and allowed fourth-margin repair error, the actual forbidden fourth cumulants, and all AP and parallelogram incidence errors. For every edge,

|w_e-p^2| <= 2p^2/r.                                        (3)

The spatial correction lemma from spatial-zero-margin-quartic-correction.md says that, for zero-color-sum real vectors v_a with |v_a(i)|<=1 and weights lambda_a>=0, one can construct a common allowed four-tensor eta satisfying all homogeneous fixed-color third margins. If S=sum lambda_a and Lambda=||sum lambda_a v_a v_a^T||, its bounds on H are

f^T G(eta)f >= sum_a lambda_a q_a(f)^2
                -[2Lambda+(7n+61440)S]||f||^2,
q_a(f)=sum_(i<j)f_ij v_a(i)v_a(j),
||eta||_infinity<=2S.                                       (4)

The construction masks forbidden four-sets and then applies the existing compatible allowed-margin inverse. It leaves every lower moment unchanged.

For an unordered pair vector f write F for its symmetric zero-diagonal matrix. Equip the larger space of all real symmetric matrices with the inner product

<X,Y>_pair = tr(XY)/2.

Then ||F||_pair=||f||. The notation ||.||_F denotes the usual Frobenius norm, so ||F||_F^2=2||f||^2.

## 3. Conditional sampling variance with an explicit loss

Fix one partition. Its 2t color populations are indexed by j. Write R_j for their counts, mu=mp=r/2 and delta_j=R_j-mu.

On each within-population pair space and each cross-population rectangle, decompose f orthogonally into a constant, a vertex-additive part, and a harmonic part. The harmonic coefficients have zero vertex degrees within a population or zero rows and columns in a rectangle.

Let b_jl be the constant on population type (j,l), indexed by a symmetric matrix b. The mixed contribution for a pair in populations j,l is u_(i,l)+u_(i',j), where i lies in j and i' in l. Each vector u_(i,l) has zero sum over i in its own population. Inside j, the mixed coefficient of {i,i'} is u_(i,j)+u_(i',j).

For each i in population j, subtracting the population average of the vertex color constraints gives

sum_(l of color C) u_(i,l) =
  2u_(i,j)/m if j has color C, and zero otherwise.             (5)

Likewise averaging the constraints over i gives

m sum_(l of color C)b_jl =
  b_jj if j has color C, and zero otherwise.                  (6)

These factors reflect that the within-population vertex-additive degree is (m-2)u_(i,j), whereas the cross-population degree is m u_(i,l).

Let H_P, M_P and A_P denote the squared pair norms of these harmonic, mixed and constant components. They sum to ||f||^2.

### 3.1 Harmonic variance

Conditionally on all counts, the selected subsets are independent and uniform in each population. In one population, the harmonic pair eigenvalue is

(R)_2(m-R)_2/(m)_4.

It is at least (1-4p) times the conditional pair inclusion probability (R)_2/(m)_2, because all counts are at most5mu/4, mu is large, and each of the last two complement factors is at least1-2p.

In two distinct populations the harmonic rectangle eigenvalue is a(R_j)a(R_l), where

a(R)=R(m-R)/[m(m-1)].

It is likewise at least (1-4p) times R_j R_l/m^2. After averaging counts, each harmonic component therefore has variance at least (1-4p) times its squared norm weighted by that population pair mean w^P_jl.

These conditional harmonic components are orthogonal to every site-linear function, every mixed conditional term, and every conditional mean.

### 3.2 Mixed variance after arbitrary site-linear regression

For i in population j, the mixed polynomial, conditional on counts, reduces to the site-linear coefficient

(R_j-1)u_(i,j) + sum_(l!=j) R_l u_(i,l).

A site-linear regression subtracts some fixed coefficient from this expression. Each population's conditional sampling variance equals a(R_j) times the squared norm of its centered site coefficients. The mixed coefficients are already centered over i in j. Since 3mu/4<=R_j<=5mu/4, we have a(R_j)>=p/2.

The count covariance on the subspace perpendicular to both global color totals has eigenvalues at least

mu(1-p)/8.

Indeed after transforming the two counts of each physical block into their total and difference, the two eigenvalues on block-sum-zero directions are t sigma^2/[2(t-1)] and 2t nu/(t-1), with sigma^2=mu(1-p)/4 and nu>=sigma^2. Removing any deterministic site-regression coefficient cannot reduce a count-linear function below its variance.

By (5), for the vector (u_(i,l))_l, the squared norm lost on the two color constants is at most 4/(tm^2) times its squared norm. Therefore the residual mixed variance is at least

[p mu(1-p)/16][1-4/(tm^2)] sum_(i,l)u_(i,l)^2
 >= p^2 M_P/32.                                              (7)

Here M_P has coefficient m-2 on within-population squared u values and m on cross-population squared u values, so M_P<=m sum u^2.

### 3.3 Population-constant variance

The conditional count polynomial of the constant component is

R^T b R/2 - sum_j b_jj R_j/2.

Its centered homogeneous quadratic part is orthogonal to all count-linear functions, because all central joint count third moments vanish. Site-linear regression has a count-linear conditional mean and therefore cannot remove this quadratic variance.

Let Pi project the 2t count coordinates off the two color-constant directions. Equation (6) implies

||Pi b Pi||_F^2 >= [1-2/(tm^2)]||b||_F^2.                    (8)

The exact activated-transfer quadratic frame from activated-transfer-quadratic-frame.md applies to the moderated rho as well. The change of variables from (Z,Y) to delta has squared minimum singular value 1/2. Since the quadratic population matrix is b/2 and nu>=sigma^2, the frame lower bound is

Var(delta^T b delta/2) >= (sigma^2)^2 ||Pi b Pi||_F^2/(8rho).

Also A_P<=m^2||b||_F^2/2. Using rho=1/64 and sigma^2=mu(1-p)/4, the variance is at least

p^2(1-p)^2[1-2/(tm^2)]A_P >= p^2 A_P/2.                     (9)

### 3.4 The averaged operator bound

Conditional variance and variance of the conditional mean add. Equations (7)-(9) and the harmonic estimate hold after any site-linear subtraction. Taking the infimum gives a lower bound for S0.

Within each partition, the pair means w^P_jl differ from p^2 by at most 2p^2/r. Since they are constant on population pairs, they multiply the three orthogonal pair components separately. Consequently

f^T S0 f >= <D_w f,f> -8p^3||f||^2
 -(63/64)p^2 E_P[M_P+A_P].                                 (10)

Indeed r>=128 implies (1-4p)(1+2/r)-1/32<=63/64, and 4p max w<=8p^3.

Let P denote the orthogonal site projection onto functions constant on the 2t populations. The within-population constant plus additive squared pair norm is at most the sum of squared site degrees divided by m-2. On a cross rectangle, it is at most the sum of squared row and column degrees divided by m. Summing gives

M_P+A_P <= [m/(m-2)]||FP||_F^2.

Write T=E_P P. Since P is an orthogonal projection,

E_P||FP||_F^2 = ||F T^(1/2)||_F^2.

Our m>=258 gives (63/64)m/(m-2)<=127/128. Hence

f^T S0 f >= <D_w f,f>-8p^3||f||^2
 -(127/128)p^2 ||F T^(1/2)||_F^2.                           (11)

The coefficient strictly below one in (11) will absorb the cross terms from the separated frequency rectangle.

## 4. Site frequencies and the sector decomposition

On either parity circle of N=tm sites, the population intervals have length m. Averaging the shifted projection P gives the triangular block-averaging operator T. Its Fourier eigenvalue at frequency k is

theta_k = [sin(pi k/t)/(m sin(pi k/N))]^2

with value one at k=0. This follows by taking the squared modulus of the normalized m-term geometric sum. Equivalently T is the convolution of the interval indicator and its reflection, divided by m^2. Its trace is exactly2t, the rank of each partition projection.

For d(k)=dist(k,N Z), the inequality sin(pi x)>=2x on [0,1/2] gives

0<=theta_k<=min(1,t^2/[4d(k)^2]) when d(k)>0.                (12)

Both constant color directions vanish on F because f belongs to H. The nonconstant real site modes consist of cosine and sine waves on each parity circle, normalized to Euclidean norm one. Every mode in the bands used below has entries of magnitude at most2/sqrt(n).

Set

M=128t sqrt(r).

It is integral and 8M<N. Let P_L project onto modes with 0<d(k)<=M, P_A onto modes with 0<d(k)<=2M, and P_J onto modes with d(k)>2M. The two constant color modes can be omitted throughout.

Use the symmetric separated-frequency rectangle

X=P_L F P_J+P_J F P_L,

and write x=||X||_pair. These matrix sectors are orthogonal in the site Fourier coefficient basis. Define

E_A(F)=sum_(a,b in A) theta_b |<e_a,F e_b>|^2,

where e_a are the real orthonormal site modes in P_A. Equation (12) gives

||F T^(1/2)||_F^2
 <=E_A(F)+x^2+2theta_*||f||^2,
theta_*=t^2/(4M^2).                                         (13)

Indeed all entries outside the A-by-A square with one frequency <=M lie in X. The contribution in their low-coordinate orientation is at most x^2. Every other contribution outside A-by-A carries a column frequency greater than M and is bounded by theta_*||F||_F^2. This partition of coefficients includes both orientations of every rectangle.

## 5. A spatial correction for the full low-frequency square

There are d<=8M real modes in A and sum_(a in A)theta_a<=2t. Include the following bounded, zero-color-sum spatial vectors in (4).

For each unordered pair a<b use both

v_plus=(sqrt(n)/4)(e_a+e_b),
v_minus=(sqrt(n)/4)(e_a-e_b),

each with weight 128p^2(theta_a+theta_b)/n^2.

For each a use v_a=(sqrt(n)/2)e_a, with weight 64p^2 theta_a/n^2.

All entries have magnitude at most one. Writing F_ab=<e_a,F e_b>, the two polarized forms are

q_plus =(n/32)(F_aa+F_bb+2F_ab),
q_minus=(n/32)(F_aa+F_bb-2F_ab).

Therefore q_plus^2+q_minus^2 >= n^2 F_ab^2/128, while q_a^2=n^2 F_aa^2/64. The total positive term in (4) is at least exactly p^2 E_A(F).

Its total weight satisfies

S <= 256p^2 d(sum_a theta_a)/n^2 <=4096p^2 Mt/n^2.           (14)

Every vector has squared norm at most n, so Lambda<=nS. For n>=61440, equation (4) yields the actual allowed-support, zero-margin correction

f^T G(eta)f >=p^2 E_A(F)-40960p^2(Mt/n)||f||^2,
||eta||_infinity<=2S.                                       (15)

The weight theta_a+theta_b is crucial in (14). Counting every low-frequency pair at the largest weight would lose an unnecessary factor M/t.

Equations (11), (13), and (15) now give

f^T[S0-D_w+G(eta)]f
 >=-(127/128)p^2 x^2
   -[8p^3+2theta_*p^2+40960p^2 Mt/n]||f||^2.                (16)

The nonnegative remainder p^2 E_A(F)/128 was discarded.

## 6. Arithmetic incidence of the separated rectangle

### 6.1 The four line projections

For any symmetric matrix Y, including matrices with nonzero diagonal, define a linear coefficient map T_ar by taking the four orthogonal-family projections onto cyclic differences, cyclic sums, anticyclic differences and anticyclic sums, with all their coordinates scaled by sqrt(n/4). Thus

||T_ar Y||^2 = (n/4) sum_(four families)||P_family Y||_F^2
             <= n||Y||_F^2.                                (17)

For a symmetric zero-diagonal edge matrix, the exact line-coefficient calculation in cyclic-anticyclic-arithmetic-bound.md gives

||T_ar Y||^2=sum_d D_d(Y)^2+2sum_s S_s(Y)^2
             >=||B_arith Y||^2.                             (18)

Formula (17) is also available on intermediary matrices with diagonal entries, which avoids imposing the edge constraint on Fourier projections prematurely.

In the ordinary site Fourier basis on n sites, the cyclic difference family is spanned by the matrices u_k u_k^*, and the cyclic sum family by u_k u_k^T. Here u_k(i)=exp(2pi i k i/n)/sqrt(n), with integer k. The two anticyclic families have exactly the same descriptions at half-integer k. Indeed shifting one index by n flips the half-integer wave and produces the signed wrap in the corresponding line matrices. In each family these matrices are orthonormal for the complex Frobenius product.

The parity-circle low subspace is equivalently the union of the physical integer-frequency bands around 0 and n/2. A parity-restricted wave at frequency k is a linear combination of physical waves at k and k+n/2. Both P_L and P_J are invariant under negation of frequency. Consequently the two cyclic projections of X vanish exactly.

### 6.2 Half-integer leakage

For a half-integer frequency h and an integer k,

|<u_k,u_h>|^2
 =1/[n^2 sin^2(pi(h-k)/n)]
 <=1/[4 dist_n(h,k)^2].

Summing both tails gives, for M>=4,

sum_(k: dist_n(k,h)>=M/2)|<u_k,u_h>|^2 <=2/M.              (19)

To verify the constant, at most two integers have each successive half-integer distance. Bound the sum by one half of the reciprocal-square tail starting at a point at least M/2, then compare it to the integral starting one unit earlier. The result is at most 1/(M-2)<=2/M.

Let A=P_L F P_J. In either anticyclic coefficient of A the two site waves are u_h and u_h or u_(-h). Split h according to whether its distance from the union of the two band centers is at most 3M/2.

For h in the near group, its overlap with P_J has squared norm at most2/M by (19). Bound that factor pointwise and sum the remaining ||A^*u_h||^2 by Parseval. For h in the far group do the same with the P_L overlap and ||A u_(+/-h)||^2. Each anticyclic family therefore satisfies

||P_family A||_F^2 <=(4/M)||A||_F^2.

The same estimate holds for A^*. Since A and A^* are orthogonal and X=A+A^*, the elementary two-term square bound gives

||P_family X||_F^2 <=(8/M)||X||_F^2.

There are two anticyclic families. Together with the vanishing cyclic projections and (17), this proves

||T_ar X||^2 <=(8n/M)x^2.                                  (20)

The estimate is for arbitrary coefficients in the separated rectangle and carries no rank multiplier.

### 6.3 Returning to the balanced edge space

Let Z be the orthogonal projection of X onto the embedded edge space H. Then

||X-Z||_pair^2 <= eta_d^2 x^2,
eta_d^2=16M/n.                                              (21)

Here is the diagonal and degree calculation. The low projection P_L has at most 4M real modes, with identical diagonal leverage across sites (the cosine/sine pair has constant squared leverage within either color, and the two colors have identical dimensions). Therefore (P_L)_ii<=4M/n.

For A=P_L F P_J,

sum_i |A_ii|^2 <= (4M/n)||A||_F^2.

Also diag X=2diag A and ||A||_F^2=x^2. This gives ||diag X||^2<=16M x^2/n.

The full matrix X annihilates both fixed-color site vectors. Removing its diagonal creates only a same-color degree error at each site, equal to minus that diagonal entry. On a complete graph on N same-color vertices, the minimum pair norm squared of a correction of degree g is at most ||g||^2/(N-2). This follows from the lower eigenvalue N-2 of its vertex/edge incidence Gram. The removed diagonal itself has pair norm squared ||diag X||^2/2. Thus the distance squared to H is at most

[1/2+1/(N-2)]||diag X||^2 <=||diag X||^2,

which proves (21).

By (17), (20), (21), and the two-term square inequality,

||B_arith Z||^2
 <=||T_ar Z||^2
 <=[16n/M+4n eta_d^2]x^2.

Using (3), (17)-(18), and ||Z||_pair<=x, one obtains

||B_w Z||^2 <= p^2 e^2 x^2,

e^2=64/M+16eta_d^2+32/r^2.                                 (22)

For clarity, before substituting np^2<2, the bound is

np^4[32/M+8eta_d^2+16/r^2]x^2.

## 7. Recovering the separated-sector variance, including cross terms

Write D=D_w-gamma_d I and Y=F-Z, identifying members of H with their edge vectors in quadratic forms. Equation (2) gives ||B_w Y||^2<=<DY,Y> and ||B_w Y||<=2p||Y||. Equations (2)-(3) give

||D-p^2 I||<=3p^2/r.

Because X is the orthogonal sector projection of F, and Z the orthogonal H projection of X,

||Y||<=||F-X||_pair<=||f||,
<Z,Y>_pair=x^2-||Z||_pair^2>=0.                              (23)

Expanding at F=Y+Z and applying (21)-(23) therefore gives

<Df,f>-||B_w f||^2
 >=p^2[(1-3/r)(1-eta_d^2)-e^2]x^2
   -p^2(6/r+4e)x||f||.                                     (24)

Both the possible covariance cross term from D-p^2I and the arithmetic cross term are present in the last term.

Young's inequality bounds the final product by

x^2/512 +128(6/r+4e)^2||f||^2.

For the chosen parameter range,

3/r+eta_d^2+e^2+1/512 <= 1/256.

Finally 128(6/r+4e)^2<=9216/r^2+4096e^2. Substituting e^2 gives the uniform estimate

<D_w f,f>-||B_w f||^2
 >= gamma_d||f||^2+(255/256)p^2 x^2-p^2 J||f||^2,

J=262144/M+1048576 M/n+140288/r^2.                           (25)

The coefficient 255/256 exceeds the mixed loss coefficient 127/128 in (16).

## 8. Final margin and all support constraints

Adding (1), (16), and (25) yields

f^T[S_base+G(eta)]f
 >=p^2 [1/(32r)-8p-J-2theta_*-40960 Mt/n]||f||^2
   +(1/256)p^2 x^2.                                        (26)

At K=2^20 and t=2^80 the bracket, multiplied by r, is exactly bounded below by

97977932718389888193883552194453028028240384473266389129
/3138550867693340381917894711602595268011892341957118132224

which exceeds 1/64. The accompanying script checks the fraction directly.

This lower margin holds for the whole sequence. With M=128t sqrt(r), the term 2r theta_* equals 1/32768. All other positive costs after multiplication by r decrease with t. In particular r/M=sqrt(K)/(128sqrt(t)), r M/n=128sqrt(r)/[t(r-1/2)], r Mt/n=128sqrt(r)/(r-1/2), and rp=r/[t(r-1/2)]. These expressions decrease for r=Kt and t increasing. The smallness assumptions in (21)-(25) also improve with t.

Equation (14) gives 2S<p^4/1024 at the same parameters, with the relative correction decreasing along the sequence. Indeed (2S)/p^4<=8192Mt/(n^2p^2), and np^2>1. The previous allowed moments were at least p^4/512 and at most7p^4. Adding eta therefore leaves every allowed value strictly positive and at most8p^4. Every forbidden value remains zero. The earlier local four-bit atom argument applies with the upper constant8, since p<=1/256.

All homogeneous fixed-color degree-three margins of eta are exactly zero by (4). Thus the color-refined cardinality identities through degree four still hold. They imply that the site/edge color-incidence vectors are exact Schur kernels. With the site covariance positive on the perpendicular of its two fixed-color kernels and the exact cross-block range conditions, (26) proves positivity of the entire degree-at-most-two moment matrix.

The construction can also be chosen rational. The initial count law, lower moments, support mask, and compatible right inverse are rational. There are finitely many spatial vectors and weights at each parameter. Approximate them by rational color-balanced vectors and nonnegative rational weights, scaling slightly into the unit cube if needed. The resulting allowed repair remains exactly in the rational zero-margin subspace. By continuity in this finite-dimensional space, the strict Schur margin on H and strict positive allowed entries persist. The forced kernels and zero entries persist by the exact rational linear identities. The explicitly written Fourier construction itself uses real algebraic waves.

## 9. Verification and scope

verify_degree_four_spatial_completion.py checks the population mixed/constant degree identities and projection-energy bound on exact rational examples. It checks the polarization identity and computes every scalar cost in (22)-(26) at t=2^80,2^82,2^100 with exact integer and Fraction arithmetic. The monotonicity argument in section8 establishes the infinite sequence analytically.

The finite script does not enumerate the enormous moment matrix. The general operator arguments and previously proved comparison, margin inverse, count frame, and weighted incidence estimate supply its positivity proof. The complete construction awaits independent review and Lean formalization.

The resulting pseudomoments provide a barrier for the specific degree-four pair-moment proof strategy. To solve the original Erdős problem one must control actual Sidon sets or bring in further constraints.
