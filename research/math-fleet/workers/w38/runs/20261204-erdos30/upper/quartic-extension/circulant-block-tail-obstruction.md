# A circulant obstruction to the exchangeable block-count quartic baseline

Status: ordinary mathematical proof with exact rational diagnostics; not Lean checked. This closes the proposed positivity inequality for the specified block-count family followed by the bounded repair described below. It neither proves nor disproves Erdos30.

## 1. Precise statement and scope

Take K = 2^20. Let t = q^2 for an even integer q >= 1024, and put

r = Kt, B = tr(r - 1/2), m = B/2, n = tB = 2tm, p = r/B, mu = mp = r/2.

All population sizes and counts used below are integers. A uniformly shifted cyclic partition consists of t physical blocks of B sites. Splitting each block by site parity gives 2t populations of m sites. Conditional on their counts, the selected subsets are independent uniform subsets of the populations.

Allow ANY law of these counts with the same joint moments through degree three as the variable-total law in variable-count-pair-law-and-fourth-tails.md, and with every count in [r/4, 3r/4]. In particular this includes the small-amplitude, independent heavy-tail, and activated-transfer laws already proposed. The proof does not require a bound on their fourth central moments beyond that implied by the count support.

Write R_j for a population count, delta_j = R_j - mu, and

sigma^2 = r(1-p)/8,
nu = [B^2 p(1-p) - sigma^2]/[4(B-1)],
v = Var(R_j) = sigma^2/4 + nu <= 9mu/16.

The required lower moments are E delta_j = 0, all joint central third moments zero, and, for different physical blocks of the same parity,

E delta_j delta_l = -v/(t-1).

All color totals are fixed. The genuine site moments through degree three, the cubic AP repair, and the site covariance are therefore identical throughout this count-tail family.

Let S0 be the genuine pair Schur complement after constants and all site-linear functions have been removed. Let D_bad place the genuine fourth moment of every forbidden four-set in its three disjoint-pair positions. The previously derived repair gives

S_final = S0 - D_bad + E_repair

on the color-balanced pair space H, with

||E_repair|| <= (86400 sqrt(t) + 332176) p^3 + 884736 p^4.        (1)

Here H consists of pair coefficients with zero color-specific degree at every site. The bound (1) includes the cubic cross-Schur change, the intersecting-pair changes, and the chosen allowed-support fourth-margin repair.

For every count law in the stated family, there is one common nonzero f in H such that

f^T S_final f < -p^2 ||f||^2 / (160t).                         (2)

Thus this entire count-tail family with the stated bounded repair fails full pair PSD, including along arbitrarily large allowed t. The conclusion does not exclude spatially nonexchangeable fourth moments, other lower-moment models, or a larger zero-margin fourth perturbation outside the bound (1).

## 2. The same explicit circulant vector at every partition offset

Set

L = m/(4q) = K q^3 (2Kq^2 - 1)/16.

It is an integer, and 8L <= m. On each parity circle of length N = tm define the lag coefficients

g_h =  1  for L <= h < 2L,
g_h = -2  for 2L <= h < 3L,
g_h =  1  for 3L <= h < 4L,

with all other short lag coefficients zero, and mirror these values at N-h. Use identical coefficients on the two parity circles; every opposite-parity pair has coefficient zero. Call the resulting unordered-pair vector f.

Direct finite sums give

sum_h g_h = 0,
sum_h h g_h = 0,
sum_h g_h^2 = 6L,
sum_h h g_h^2 = 15L^2 - 3L.                                  (3)

Every same-parity vertex degree is 2 sum g_h = 0; every opposite-parity degree is zero. Hence f belongs to H.

For any translated partition, the total pair coefficient inside one color population is

sum_h (m-h)g_h = 0.

The total coefficient in the rectangle between two adjacent populations of the same color is

sum_h h g_h = 0.

All other population rectangles vanish. Translation invariance makes these statements valid at EVERY partition offset, including the cyclic wrap.

Consequently the orthogonal projection of f onto pair coefficients constant on each population-pair type is zero. Equivalently,

E[q_f | partition, counts] = 0,
q_f = sum_(a<b) f_ab X_a X_b.                                  (4)

The quadratic count-frame gain from activated transfers is therefore identically zero on this f.

The exact pair norm is

E0 := ||f||^2 = n sum_h g_h^2 = 6nL = 12tmL.                   (5)

## 3. Exact size of the mixed conditional ANOVA component

Define the cumulative profile G(i) = sum_(h<=i) g_h, taking i = 0,...,4L-1. Equations (3) imply sum_i G(i) = 0. Summing the three arithmetic progressions gives

Q := sum_i G(i)^2 = L^3 + L.                                  (6)

Inside an m-site population, the within-population row-degree vector has two disjoint boundary profiles, each a signed or reversed copy of G. Their supports are disjoint because 8L <= m. Its squared norm is 2Q.

For the rectangle between adjacent populations, the row-degree profile and the column-degree profile each have squared norm Q. Each profile has sum zero. At a boundary site, the within-population degree h_i is the negative of the degree toward the adjacent population; the other neighboring population contributes zero there.

For a symmetric within-population pair vector with total zero and degree vector h, the vertex-additive projection is

f_add(i,j) = [h_i+h_j]/(m-2),

and has squared pair norm ||h||^2/(m-2). For a rectangular matrix of total zero, its row/column projection has squared norm (||row||^2+||col||^2)/m.

There are 2t within-population pieces and 2t adjacent same-color rectangles. Therefore the total mixed pair projection has squared norm

M = 4t Q [1/(m-2) + 1/m],

and

M/E0 = 2(L^2+1)(m-1)/[3m^2(m-2)]
     >= 2L^2/(3m^2)
      = 1/(24t).                                              (7)

These identities are independent of the partition offset.

## 4. Uniform upper bound on the genuine Schur variance

Conditional on a partition and its counts, ordinary product-sampling ANOVA splits q_f into mutually orthogonal pieces:

- within-population pair coefficients with zero vertex degrees;
- cross-population matrices with zero row and column sums;
- site-linear pieces produced by the mixed pair projection.

The conditional mean is zero by (4). Orthogonality follows directly by integrating the independent uniform subset in one population: harmonic pair terms are orthogonal to all site-linear terms, and a row/column-balanced rectangle has zero conditional integral in either of its populations.

The Schur residual only decreases variance, so

f^T S0 f <= Var(q_f).

We bound each ANOVA component.

### 4.1 Harmonic within-population pieces

For a uniform R-subset of m sites, the exact degree-two harmonic eigenvalue is

lambda_2(R) = (R)_2 (m-R)_2 / (m)_4.

Every allowed count is at least two. Thus lambda_2(R) <= (R)_2/(m)_2. Its expectation is the same-population pair moment p^2-alpha, where alpha = 7p(1-p)/[8(B-1)]. In particular the expected coefficient is at most p^2.

### 4.2 Harmonic cross-population rectangles

Write a(R) = R(m-R)/[m(m-1)]. The exact coefficient is a(R_j)a(R_l). Every nonzero cross rectangle in f joins different physical blocks of the same parity. Their count covariance is -v/(t-1), and hence

E[a(R_j)a(R_l)]
 <= E[R_j R_l]/(m-1)^2
 <= p^2 [m/(m-1)]^2
 <= p^2(1+3/m).                                               (8)

The last inequality holds for m >= 3.

### 4.3 The mixed coefficient and its fourth-moment sign

Fix a boundary profile in population j, with adjacent same-color population l. The conditional linear coefficient at a site with within-population degree h_i is

h_i [(R_j-1)/(m-2) - R_l/m].

The profile has sum zero, so its conditional variance is its squared profile norm times

a(R_j) [(R_j-1)/(m-2) - R_l/m]^2.

Put

a0 = (2p-1)/(m-2),
W = delta_j/(m-2) - delta_l/m.

The bracket is a0+W. Also

a(R_j) = pm(1-p)/(m-1)
       + (1-2p)delta_j/(m-1)
       - delta_j^2/[m(m-1)].

All joint central third moments vanish. The linear contribution remaining in the expectation is

2a0 (1-2p) E[delta_j W]/(m-1) <= 0,

because a0<0 and

E[delta_j W] = v/(m-2) + v/[(t-1)m] > 0.

The fourth-moment contribution is

-E[delta_j^2(a0+W)^2]/[m(m-1)] <= 0.                           (9)

This is the decisive sign. Increasing the count tails cannot create the needed mixed variance.

Dropping the two nonpositive terms gives

E[a(R_j)(a0+W)^2]
 <= pm/(m-1) {
      (1-2p)^2/(m-2)^2
      + v[1/(m-2)^2 + 1/m^2 + 2/((t-1)m(m-2))]
    }.                                                       (10)

After dividing by p^2 times the mixed pair norm per squared profile degree, 1/(m-2)+1/m, the coefficient is at most

theta =
 m^2(m-2)/[2p(m-1)^2] {
   (1-2p)^2/(m-2)^2
   + v[1/(m-2)^2+1/m^2+2/((t-1)m(m-2))]
 }.

For m>=32 and t>=64,

m^2(m-2)/[2p(m-1)^2] < m/(2p),
(1-2p)^2/(m-2)^2 <= 2/m^2,

and

m^2[1/(m-2)^2+1/m^2+2/((t-1)m(m-2))]
 <= 256/225 + 1 + 32/945
 <= 9/4.

Using v<=9mu/16 and mu>=16 yields

theta <= 1/mu + 81/128 <= 89/128 < 3/4.                      (11)

Combining the three orthogonal pieces, then averaging partitions and counts, proves

f^T S0 f
 <= p^2[(1+3/m)(E0-M) + (3/4)M]
 <= p^2[1+3/m-1/(96t)]E0.                                   (12)

No unproved spectral comparison and no unspecified fourth count moment is used in (12).

## 5. Ordinary-difference energy of the same vector

Let D_d = sum_(a<b,b-a=d) f_ab. At physical differences 2h and n-2h the respective values are (n-2h)g_h and 2h g_h. Thus

sum_d D_d^2 = sum_h [(n-2h)^2+(2h)^2]g_h^2
            >= (n-10L+2)E0
            >= (n-10L)E0.                                   (13)

The lower bound follows directly from (3), dropping the nonnegative 8h^2 terms. Its scale explains the obstruction: this f retains nearly maximal forbidden-difference energy, while losing a proportion at least 1/(96t) of genuine pair variance.

## 6. Uniform fourth-moment deviation over all the count tails

Fix four distinct sites and a partition. Their population counts may repeat. Every count has mean mu, variance at most mu, deviation bounded by mu/2, and all joint central third moments vanish.

Expanding the product of four counts gives

|E product C_i - mu^4| <= 6mu^3 + mu^3/4 = 25mu^3/4.

Indeed the six covariance terms cost at most 6mu^3. Holder's inequality and

E delta_i^4 <= (mu/2)^2 E delta_i^2 <= mu^3/4

bound the central fourth product by mu^3/4, even with repeated population indices.

For the actual four-site probability, repeated count factors must be replaced by falling factorials. The sum of the four sequential decrements is at most six. A telescoping product comparison, with all factors between zero and 3mu/2, bounds this change by

6(3mu/2)^3 = 81mu^3/4.

The numerator therefore differs from mu^4 by at most 53mu^3/2. The sampling denominator D obeys

m^4(1-6/m) <= D <= m^4.

For m>=12,

|m_Q-p^4|/p^4 <= 53/mu + 12/m <= 130/r < 200/r.               (14)

Averaging the partitions preserves this pointwise bound.

## 7. The forbidden-deletion lower bound

The previously established AP-incidence decomposition in ap-vertex-reduction-and-rank.md gives, on H (which is contained in the zero-total-vertex-degree space),

A_forbid >= B_arith^T B_arith - 40I.

Here B_arith records ordinary difference and ordinary sum incidences. The graph of forbidden disjoint-pair positions has maximum degree at most 7n. Combining this degree bound with (14) gives

||D_bad - p^4 A_forbid||
 <= 1400 n p^4/r
 < 2800 p^2/r,

because np^2 = r/(r-1/2) < 2.

Discard the nonnegative ordinary-sum energy and use (13). Since n>10L+40 and np^2>1,

f^T D_bad f
 >= p^2[1-(10L+40)/n-2800/r]E0.                             (15)

Consequently (12) and (15) imply

f^T(S0-D_bad)f/E0
 <= p^2[3/m+40/n+2800/r+5/(4t sqrt(t))-1/(96t)].              (16)

In particular the genuine-baseline positivity inequality previously marked OPEN is false for this family.

## 8. Exact parameter check, including every repair term

Multiplying the upper bound from (1) and (16) by t/p^2 gives the dimensionless quantity

U(t) =
 3t/m + 40t/n + 2800/K + 5/(4sqrt(t)) - 1/96
 + (86400sqrt(t)+332176)pt + 884736p^2 t.                     (17)

At K=t=2^20, exact integer/rational arithmetic gives

r = 1099511627776,
m = 633825300113826470372199890944,
n = 1329227995784311409993999745692991488,
L = 154742504910602165618212864,

and

U =
-6737167052924422180384042873998247460879
/1045347431180172221809315838152051531972608
< -1/160.                                                   (18)

The scaled repair term alone is

3124575466420045801243/38685626227632949218508808.

There is no floating-point step in this comparison.

The conclusion holds for every allowed t=q^2 >= 2^20. To see this, rewrite the positive terms in U as

6/[K t(Kt-1/2)],
40/[K t^2(Kt-1/2)],
2800/K,
5/(4sqrt(t)),
86400sqrt(t)/(Kt-1/2),
332176/(Kt-1/2),
884736/[t(Kt-1/2)^2].

Each nonconstant term decreases with t. For the only less immediate one, x/(Kx^2-1/2) decreases for x>0 with positive denominator: cross-multiplication at x2>=x1 leaves

(x2-x1)(K x1 x2 + 1/2) >= 0.

Thus (18) proves (2) throughout the stated infinite parameter range.

## 9. What is closed and what remains available

The earlier conditional PSD cubic construction, fixed-difference Gram results, color-refined nonnegative quartic extension, count-frame inequality, and cyclic/anticyclic arithmetic bound remain valid at their stated scopes. This result identifies a particular common residual direction where the proposed exchangeable count-tail baseline has insufficient variance. It invalidates the hoped-for global pair PSD inequality for that family and its bounded repair.

Further progress must change something outside the refuted family, for example spatial fourth correlations within the populations, a materially different lower-moment model, or another proof strategy. This note does not assert that every degree-four relaxation has a countermodel or that the original Sidon problem is settled.

## 10. Reproducibility

verify_circulant_block_tail_obstruction.py uses only the Python standard library and exact Fraction arithmetic. It checks finite local geometries at (t,m,L) = (8,32,2), (16,64,4), and (64,128,8): zero population-pair totals, zero total site degrees, the cumulative-profile square identity, the exact mixed projection norm, and the difference-energy bound.

It separately checks the actual enormous parameter witness using closed-form integers and fractions: theta<3/4, M/E0>=1/(24t), every scalar comparison used in (11), and U<-1/160. It does not enumerate the enormous pair matrix, and it does not substitute finite experiments for the symbolic argument above.

The saved JSON is the complete stdout of the script. Ordinary mathematical review and these exact diagnostics are distinct from Lean kernel verification; this packet has not been Lean checked.
