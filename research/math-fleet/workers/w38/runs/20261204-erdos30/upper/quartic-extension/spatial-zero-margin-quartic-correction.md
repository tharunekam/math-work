# Spatial fourth-moment corrections with exact support and zero third margins

Status: ordinary constructive lemma and exact algebra diagnostics; not Lean checked. This supplies a correction outside the exchangeable count-tail family refuted in circulant-block-tail-obstruction.md. It does not establish full quartic PSD and does not solve Erdos30.

## 1. Setting and prerequisites

There are n = 2N sites, with N sites of each parity color. A forbidden four-set is one containing a three-term arithmetic progression or an ordinary Sidon parallelogram. Write G(h) for the pair matrix which puts the common value h_Q in every disjoint-pair position whose union is Q, and puts zero in intersecting and diagonal positions.

Let H be the pair-coefficient space with zero color-specific vertex degrees:

sum_(j of color C, j!=i) f_ij = 0 for every site i and color C.

For pair coefficients f write F for the symmetric zero-diagonal matrix with entries F_ij=f_ij. Thus ||F||_F^2=2||f||^2.

We use the already derived allowed-support color-margin right inverse R_good from nonnegative-quartic-extension.md and its pair-space estimate from quartic-margin-repair-residual-bound.md. For a compatible family b of color-refined triple margins which vanishes on AP triples, these prerequisites say

L R_good b = b,
R_good b is supported on allowed four-sets,
||R_good b||_infinity <= 15||b||_infinity/(N-183),              (1)
|f^T G(R_good b)f| <=4096||b||_infinity ||f||^2 on H.          (2)

Use N>=363 for the stated uniform residual bound. A non-AP triple has at most twelve forbidden fourth cofaces, and the graph of forbidden disjoint-pair entries has maximum degree at most7n. These combinatorial bounds were established in ap-vertex-reduction-and-rank.md and the quartic-extension packet.

The construction below leaves every moment of degree at most three unchanged. Its exact zero color-refined triple margins also preserve all fixed-color fourth-moment identities.

## 2. General finite spatial-frame construction

Choose finitely many real vectors v_a on the sites and nonnegative weights lambda_a such that

|v_a(i)| <= 1,
sum_(i of color C) v_a(i) = 0 for each color C.

Put

S = sum_a lambda_a,
Lambda = ||sum_a lambda_a v_a v_a^T||_operator.

For every four-set define the common tensor

h_Q = sum_a lambda_a product_(i in Q) v_a(i).

Let h_good be h on allowed four-sets and zero on forbidden ones. Finally set

b = -L h_good,
eta = h_good + R_good b.                                    (3)

This is a completely specified linear construction once the spatial frame and the existing right inverse are fixed.

It has exact properties:

eta_Q = 0 on every forbidden four-set,
L eta = 0,
||eta||_infinity <= S[1+225/(N-183)].                         (4)

In particular eta respects common four-index values and all color-specific triple margins simultaneously.

To justify applicability of R_good, b belongs to the compatible margin image because it is -L of an actual four-tensor. On an AP triple every coface of h_good is zero, so b is zero there. For a non-AP triple T and a color C, the unmasked margin for one spatial vector is

product_(i in T) v_a(i) sum_(x in C outside T) v_a(x)
 = -product_(i in T) v_a(i) sum_(x in T of color C) v_a(x),

whose magnitude is at most three. Masking removes at most twelve further cofaces. Thus

||b||_infinity <=15S.                                       (5)

Equations (1), (3), and (5) prove (4).

## 3. Exact quadratic identity and a quantitative lower bound

For a single real vector v, put

q_v(f) = sum_(i<j) f_ij v_i v_j.

There is an exact identity, with no balance assumption on f:

f^T G((product_(i in Q)v_i)_Q) f
 = q_v(f)^2
   -sum_i v_i^2 (Fv)_i^2
   +sum_(i<j) f_ij^2 v_i^2 v_j^2.                           (6)

Indeed expand q_v(f)^2. The sum of squared weighted vertex degrees counts an ordered pair of distinct intersecting edges once and an edge paired with itself twice. Subtract that sum and then add the displayed diagonal term. Precisely the ordered disjoint-pair terms remain.

The final term in (6) is nonnegative. Moreover

sum_a lambda_a sum_i v_a(i)^2(Fv_a)_i^2
 <=sum_a lambda_a ||Fv_a||^2
 <=Lambda ||F||_F^2
 =2Lambda ||f||^2.

The unmasked tensor therefore satisfies

f^T G(h)f >=sum_a lambda_a q_(v_a)(f)^2-2Lambda||f||^2.

Masking the forbidden graph costs at most7nS in operator norm, because each entry has magnitude at most S and each row has at most7n such positions. The correction R_good b costs at most61440S on H by (2) and (5). Thus, for every f in H,

f^T G(eta)f
 >= sum_a lambda_a q_(v_a)(f)^2
    -[2Lambda+(7n+61440)S]||f||^2.                          (7)

This gives a large positive contribution on selected pair directions with an explicit bounded negative contribution elsewhere. No assertion that G(eta) itself is PSD is made; its pair diagonal is zero, so such an assertion would generally be impossible.

## 4. Preservation of nonnegative local probabilities

Suppose an existing allowed quartic extension has

p^4/512 <= y_Q <=7p^4

on allowed four-sets, zero on forbidden ones, and the lower moments and local-atom bounds from quartic-baseline-positivity-reduction.md.

For N>=408, equation (4) gives ||eta||_infinity<=2S. Therefore

S <= p^4/1024                                               (8)

ensures all new fourth moments y_Q+eta_Q are nonnegative and at most8p^4. Every forbidden value stays zero.

All moments through degree three are unchanged. Each four-bit atom changes by at most ||eta||_infinity. The previous lower-atom argument still applies with8p^4 in place of7p^4; for example a non-AP three-one atom is at least p^3/16-8p^4. Taking p<=1/256 suffices for all the earlier local-atom inequalities. The actual Erdos30 model parameters are far inside this range.

Thus (3) can be added to that extension without sacrificing support, common four-index consistency, exact color margins, or local four-bit nonnegativity. Full pair PSD remains the separate inequality considered below.

## 5. An explicit cyclic Fourier frame

The general construction permits arbitrary bounded spatial vectors. A useful exact choice targets low-frequency arithmetic pair directions.

Assume n is even and n>=16. Choose M distinct integers k in the range

1 <= k < n/8.

For each chosen k use the four real waves

v_(k,theta)(i) = cos(2pi k i/n + theta),
theta in {0, pi/4, pi/2, 3pi/4},

all with the same weight lambda>=0.

Each wave has absolute value at most one and zero sum within each parity color. The standard finite geometric-series identity proves these color sums. Across distinct frequencies the sine/cosine two-dimensional spaces are orthogonal, and the four-phase covariance in one such space is twice its cosine/sine outer-product sum. Consequently

S=4Mlambda,
Lambda=nlambda.                                             (9)

The pair-frame directions are

T_k(i,j)=cos(2pi k(i-j)/n),
U_k(i,j)=cos(2pi k(i+j)/n),
V_k(i,j)=sin(2pi k(i+j)/n),   i<j.

For every f, direct expansion of the four phases gives

sum_theta q_(v_(k,theta))(f)^2
 = <T_k,f>^2 + [<U_k,f>^2+<V_k,f>^2]/2.                    (10)

For example, with x=<cos_i cos_j,f>, y=<sin_i sin_j,f>, and z=<cos_i sin_j+sin_i cos_j,f>, the four values are x, y, (x+y-z)/2, and (x+y+z)/2. Their squares sum to (x+y)^2+[(x-y)^2+z^2]/2.

## 6. Exact color-balanced projection and frame eigenvalues

Let P_H denote orthogonal projection onto H. The raw opposite-color vertex degrees of T_k,U_k,V_k are zero. Their same-color degrees at site i are respectively

-1, -cos(4pi k i/n), -sin(4pi k i/n).

The within-color degree-zero projection therefore gives

T'_k(i,j) = T_k(i,j) + 1_same_color(i,j)/(N-1),

U'_k(i,j) = U_k(i,j)
 +1_same_color(i,j)[cos(4pi k i/n)+cos(4pi k j/n)]/(N-2),

V'_k(i,j) = V_k(i,j)
 +1_same_color(i,j)[sin(4pi k i/n)+sin(4pi k j/n)]/(N-2).       (11)

These are exactly P_H T_k, P_H U_k, and P_H V_k.

Finite Fourier orthogonality, including the removed diagonal, gives the following complete Gram table:

<T'_k,T'_l> = (n^2/4)1_(k=l) - n^2/[2(n-2)],

<U'_k,U'_l> = <V'_k,V'_l>
 = [n^2(n-5)/(4(n-4))]1_(k=l),

and every T'/U', T'/V', or U'/V' inner product is zero.           (12)

The restriction k<n/8 excludes all needed frequency aliases, both globally and inside either parity color. One must retain the common negative off-diagonal in the Toeplitz Gram table; those projected vectors are not mutually orthogonal.

Let V_spatial be the span of all3M vectors in (11). The Toeplitz Gram matrix in (12) has smallest eigenvalue

n^2(n-2-2M)/[4(n-2)].

Each half-weighted Hankel direction in (10) has eigenvalue

n^2(n-5)/[8(n-4)].

Because M<n/8 and n>=16, both are at least n^2/16. In particular the dimension of V_spatial is exactly3M. Equations (10)-(12) therefore imply, on H,

sum_(k,theta) q_(v_(k,theta))(f)^2
 >=(n^2/16)||P_(V_spatial)f||^2.                            (13)

This is an exact finite Fourier calculation, not a numerical spectral inference.

## 7. The resulting spatial lift

Combining (7), (9), and (13),

f^T G(eta)f
 >= lambda(n^2/16)||P_(V_spatial)f||^2
    -lambda[2n+(28n+245760)M]||f||^2.

For n>=245760 and M>=1, this simplifies to

f^T G(eta)f
 >= lambda(n^2/16)||P_(V_spatial)f||^2
    -31lambda Mn||f||^2.                                   (14)

Given a desired lift delta>0, choose lambda=16delta/n^2. Then the exact support- and margin-preserving correction obeys

f^T G(eta)f
 >=delta||P_(V_spatial)f||^2
   -496delta(M/n)||f||^2,                                  (15)

and

||eta||_infinity <=128delta M/n^2.                          (16)

The small cost in (15) comes from the ratio M/n. The matrix receives a lift in only3M chosen directions, so its zero diagonal does not prevent this estimate: the compensating negative part is explicitly bounded.

Condition (8), or equivalently

delta <= p^4 n^2/(65536M),                                  (17)

preserves the preceding local nonnegativity bounds.

## 8. A precise new remaining inequality

Let S_base denote the already support- and margin-repaired pair Schur matrix before adding eta. Its positivity by itself was refuted for the exchangeable block-count family. The new sufficient comparison is instead

S_base >= gamma I - delta P_(V_spatial) on H                (18)

for specified gamma,delta>0 and a specified band of M frequencies.

If (18) holds, then (15) proves positivity of the corrected Schur matrix whenever

496delta M/n < gamma,

while (17) preserves the common-support and local-probability properties.

For instance, a hypothetical complementary margin gamma=eta0 p^2/r and a lift delta=2p^2 would require M < eta0 n/(992r). This is only a parameter illustration: neither the needed complementary comparison (18) nor its validity for a particular Fourier band has been proved here.

Anticyclic arithmetic modes may require another spatial frame. Adding any further bounded frame uses the general construction (3)-(7); one must count its total weight and covariance norm explicitly. Nothing in this note assumes those additional modes have already been controlled.

## 9. Diagnostics and research boundary

verify_spatial_quartic_correction.py checks the raw identity (6) by exact integer arithmetic for sixteen finite cases, and checks the masked color-margin bound directly. It then uses exact arithmetic in Q[z]/(z^(n/2)+1) to verify (11)-(12) and the four-phase identity for n=16 with one frequency and n=32 with three frequencies. All reported quantities are exact rational or cyclotomic values.

The general allowed-margin inverse and residual estimate are cited prerequisites, not re-proved or independently recompiled by this diagnostic. The complete construction is ordinary mathematics and has not been Lean checked.

This packet provides actual coherent four-index corrections with the required support and margins. It identifies a concrete way to add variance that the rejected count-tail construction could not supply. A full quartic PSD extension still depends on the complementary spectral comparison (18); Erdos30 remains unresolved.
