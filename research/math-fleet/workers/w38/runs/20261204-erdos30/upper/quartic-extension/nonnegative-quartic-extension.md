# A nonnegative, color-compatible quartic extension with all Sidon zeros

Status: complete ordinary construction extending parity-balanced-cubic-countermodel.md; not Lean checked. This proves common four-support consistency, both fixed-color fourth margins, all forbidden-support zeros, and every local four-bit probability table. It DOES NOT prove positivity of the full pair Gram matrix.

## 1. Input and output

Use the reviewed cubic model with K=2^20, t>=64 divisible by4, r=Kt, B=tr(r-1/2), n=tB, N=n/2, k=tr, p=r/B. Let A,B denote the two site parity classes, each of size N, and c=k/2 their fixed selected counts. Let m_S be the genuine globally parity-balanced block-law moments before the AP repair.

The existing repaired moments y_S, |S|<=3, have exact color-cardinality identities, vanish on AP triples, satisfy p^2/2<=y_ij<=2p^2, and satisfy p^3/16<=y_T<=3p^3 for every non-AP triple. On non-AP triples the repair is bounded by

|y_T-m_T| <= 72p^3/(N-4).

Here p<=1/64 and N>=100000, with very large margins. Genuine distinct four-site moments satisfy

p^4/16 <= m_Q <= 3p^4.

Indeed every conditional color-block count is between3r/8 and5r/8; for up to four selected sites each sequential sampling factor lies between p/2 and5p/4.

We construct one rational value y_Q for each four-set Q. It will be zero when Q is not strong Sidon and will lie in[p^4/32,4p^4] otherwise. Its definition is by SUPPORT, so the three pairings of Q automatically have the same value.

## 2. Full color-refined fourth-margin map

Let L send a vector on four-sets to rows indexed by a triple T and completion color C:

(Lv)_(T,C)=sum_(x in C, x notin T) v_(T union{x}).

The five four-set color compositions AAAA,AAAB,AABB,ABBB,BBBB are independent blocks. We construct a rational right inverse R on the compatible image of L and prove

||R b||_infinity <= 15 ||b||_infinity/(N-3).

### 2a. Pure-color inclusion inverses

The degree-vector-to-pair inverse on N sites is

(R2 d)_ij=(d_i+d_j)/(N-2)-D/[(N-1)(N-2)], D=sum_i d_i.

For a pair vector b, set s_i=sum_(j!=i)b_ij and S=sum_(i<j)b_ij. The pair-to-triple inverse is

(R3 b)_ijk=(b_ij+b_ik+b_jk)/(N-4)
 -(s_i+s_j+s_k)/[(N-4)(N-3)]
 +2S/[(N-4)(N-3)(N-2)].

For a triple vector b, set s_e=sum_(T contains e)b_T, t_i=sum_(T contains i)b_T, and S=sum_Tb_T. The triple-to-four-set inverse is

(R4 b)_Q
 =sum_(T subset Q, |T|=3)b_T/(N-6)
 -sum_(e subset Q, |e|=2)s_e/[(N-6)(N-5)]
 +2sum_(i in Q)t_i/[(N-6)(N-5)(N-4)]
 -6S/[(N-6)(N-5)(N-4)(N-3)].

To check R4, contract its four numerator types over the fourth vertex. The results are respectively

(N-6)b_T + sum_(e subset T)s_e,
(N-5)sum_(e subset T)s_e + 2sum_(i in T)t_i,
(N-4)sum_(i in T)t_i + 3S,
(N-3)S.

The displayed coefficients cancel all but b_T. R2 and R3 follow by the same direct contraction.

Their exact sup operator norms are

||R2||=3/(N-1), ||R3||=7/(N-2), ||R4||=15/(N-3).

For R4, the coefficient of an input triple T in an output Q depends only on j=|T intersect Q|. For j=3,2,1,0 these coefficients are respectively

1/(N-3),
-1/[(N-4)(N-3)],
2/[(N-5)(N-4)(N-3)],
-6/[(N-6)(N-5)(N-4)(N-3)].

Their absolute row sums are(4+6+4+1)/(N-3). The analogous sums for R3 and R2 are(3+3+1)/(N-2) and(2+1)/(N-1).

### 2b. Three sites of one color and one of the other

For AAAB write the four-set value as u_(abc,z), with a,b,c in A and z in B. Its two margin types are

beta_abc=sum_z u_(abc,z),
gamma_(ab,z)=sum_(c in A outside{a,b})u_(abc,z).

Compatibility is sum_z gamma_(ab,z)=(L_A beta)_ab, where L_A contracts a triple in A to its pair margin. Set

delta_(ab,z)=gamma_(ab,z)-(L_A beta)_ab/N,
(Rb)_(abc,z)=beta_abc/N+(R3 delta_z)_abc.

The sum over z of delta_z is zero, so both margin types are returned exactly. If ||b||<=M, then ||delta_z||<=(2-2/N)M. Hence

||Rb|| <= [1/N+(2-2/N)7/(N-2)]M <=15M/(N-3).

ABBB is symmetric.

### 2c. Two sites of each color

View u as a matrix Y on A-pairs by B-pairs. Let D_A,D_B be the respective vertex/pair incidence maps. The two margin types are

P=Y D_B^T, Q=D_A Y,

and their compatibility is D_A P=Q D_B^T. Let R_A,R_B be the R2 inverses. Then

Y=R_A Q+P R_B^T-R_A(D_A P)R_B^T

has precisely the required margins. Since ||D_A P||<= (N-1)||P|| and ||R_A||=||R_B||=3/(N-1), its sup norm is at most15M/(N-1), below15M/(N-3).

These formulas also characterize the compatible image: pure-color rows are arbitrary, AAAB/ABBB need their stated single-contraction compatibility, and AABB needs its double-contraction compatibility.

## 3. Restricting the inverse to allowed four-sets

Call a four-set forbidden when it contains an AP triple or is a four-point parallelogram. These are exactly the four-sets that fail strong Sidon. Let P_bad and P_good be the two column projections.

A non-AP triple T has at most12 forbidden cofaces. Three pairs of T have at most three AP completions each, and a four-point parallelogram supplies at most the three possible missing values a+b-c,a+c-b,b+c-a.

Let W be the space of compatible L-margin vectors which vanish on every AP-triple row, in both completion colors. For b in W, define T_bad b=L P_bad Rb. This operator preserves W. Compatibility follows because it is an L-margin vector; on an AP triple every coface is forbidden, so(T_bad b)_AP=(LRb)_AP=b_AP=0.

On a non-AP row there are at most12 bad cofaces, so

||T_bad b||_infinity<=180||b||_infinity/(N-3).

For N>183 this is a contraction. Therefore

R_good = P_good R (I-T_bad)^(-1)

is an allowed-support right inverse on W, with

||R_good|| <=15/(N-183).

Indeed L P_good R=I-T_bad on W. All maps and the inverse are rational in finite-dimensional rational coordinates.

## 4. Exact target margins and their compatibility

Set the target for a triple T and color C to

tau_(T,C)=(c-|T intersect C|) y_T.

These are compatible full-color margins. For AAAB, the required compatibility is

sum_(z in B)(c-2)y_(abz)
 = c sum_(x in A outside{a,b})y_(abx),

and both sides equal c(c-2)y_ab by the already established cubic color-cardinality identities.

For AABB, each of the two double contractions equals(c-1)^2 y_az. The other composition blocks follow symmetrically or impose no compatibility condition.

Mask the genuine fourth moments: v0=P_good m_4. Define b=tau-Lv0. Then b is compatible, and every AP-triple row is zero because both tau andLv0 vanish there. Hence b lies in W.

For a non-AP triple,

b_(T,C)
 =(c-|T intersect C|)(y_T-m_T)
   +sum_(x in C giving a forbidden coface)m_(T union{x}).

The genuine color-cardinality identity was used here. Since c=Np and there are at most12 bad cofaces,

||b|| <=Np*72p^3/(N-4)+12*3p^4 <=180p^4.

Now define

y_4=v0+R_good b.

It is supported on allowed four-sets, has the exact target margins, and changes an allowed genuine moment by at most

2700p^4/(N-183).

For N>=100000 this is at most p^4/32. Hence every allowed y_Q lies in[p^4/32,4p^4]. Every forbidden y_Q is exactly zero.

## 5. All local four-bit probability tables

For four distinct sites, the Boolean atom probabilities are determined by inclusion-exclusion from these moments.

- Four selected sites: y_Q>=0.
- Three selected sites: y_T-y_Q. If T is AP, both terms vanish. Otherwise it is at least p^3/16-4p^4>=0.
- Two selected sites: at least p^2/2-6p^3>=0.
- One selected site: at least p-6p^2-4p^4>=0.
- No selected sites: at least1-4p-12p^3>=0.

All bounds follow from p<=1/64. The atoms sum to1 and have the prescribed lower margins.

## 6. What is and is not complete

The construction retains the reviewed cubic conditional PSD forms and difference caps, because it does not alter degrees0 through3. It adds a coherent assignment on every four-set, zero on all forbidden supports, with nonnegative entries, all local four-site distributions, and exact fixed-cardinality and fixed-parity identities through degree4.

It does not prove that the matrix indexed by 1, all X_i, and all X_iX_j is positive semidefinite. Local four-site positivity and global pair-Gram positivity are distinct requirements. This remaining global PSD condition is the next research target.
