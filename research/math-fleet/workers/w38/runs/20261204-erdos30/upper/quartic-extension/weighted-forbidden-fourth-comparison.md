# Weighted forbidden fourth moments and the retained arithmetic residual

Status: ordinary mathematical derivation with exact symbolic diagnostics; not Lean checked. This retains the beneficial leading fourth-moment term which the earlier uniform deviation bound discarded. It establishes a weighted comparison and a precise remaining mixed-projection problem. It does not prove full quartic PSD or Erdos30.

## 1. Parameters and a moderated activated-transfer law

Use the same variable-total lower moments as before:

K=2^20, t>=64 divisible by4, r=Kt,
B=tr(r-1/2), m=B/2, n=tB, p=r/B, mu=mp=r/2,

sigma^2=r(1-p)/8,
nu=[B^2p(1-p)-sigma^2]/[4(B-1)].

This packet selects activation probability rho=1/64. This replaces the stronger tail choice rho=64/K in activated-transfer-quadratic-frame.md; it preserves all moments through degree three.

With probability1-rho, take Z=Y=0. Conditional on the common activation event, generate Z,Y independently. Each is zero with probability1/2; otherwise choose a uniformly ordered pair of distinct physical blocks and place opposite amplitudes there.

Choose the two neighboring even Z amplitudes bracketing the second moment

E A_Z^2 = t sigma^2/rho,

and the neighboring integer Y amplitudes bracketing

E A_Y^2 = t nu/rho.

The unique rational mixtures give those second moments exactly. The color counts are

R_(j,+)=(r+Z_j)/2+Y_j,
R_(j,-)=(r+Z_j)/2-Y_j.

The first, second, and third moments are unchanged: the means and all central joint third moments vanish; variances are sigma^2,nu; each different-block covariance is minus its variance divided by t-1; and mixed Z/Y covariances vanish.

All amplitude second moments exceed24. Neighboring amplitudes therefore obey A_max^2<=2E A^2. Since rho K=16384, both maximal amplitudes are below r/16. Thus every color count lies in [3r/8,5r/8], is integral, and is a valid count in its m-site population.

This is still a member of the count-tail family whose uncorrected quartic baseline was refuted. It is being used with an additional spatial fourth-moment correction, not proposed as a repair by count tails alone.

## 2. Uniform fourth central count bound

Let delta_j=R_j-mu. Its variance v=sigma^2/4+nu is at most9mu/16, hence at most mu.

The sparse transfer law gives

E Z_j^4 <=2t(sigma^2)^2/rho,
E Y_j^4 <=2t nu^2/rho.

Conditional independence on the activation event also gives

E Z_j^2 Y_j^2 = sigma^2 nu/rho.

All odd mixed terms vanish. Therefore

E delta_j^4
 <= [t(sigma^2)^2/8 + (3/2)sigma^2 nu + 2t nu^2]/rho
 <= [65t/128+3/16]mu^2/rho
 <= t mu^2/rho.                                             (1)

Holder's inequality extends (1) to the absolute expectation of every central product of four counts, including repeated indices.

The reduced tail size in (1) is useful: after division by the four-site sampling denominator it contributes order p^4/(rho K r), with a small fixed coefficient because rho K=16384.

## 3. Exact population-multiplicity cumulant formulas

Fix a partition. Write Gamma_AB=E delta_A delta_B, and let kappa_count denote the corresponding fourth count cumulant. Let kappa_site be the fourth cumulant of four distinct site indicators. Define

b=mu(1-p), a=1-2p, D_j=(m)_j.

A same-population pair covariance is (v-b)/D_2; a different-population pair covariance is Gamma_AB/m^2. All central count third moments vanish.

For four different populations,

kappa_site = kappa_count/m^4.

For the pattern A,A,B,C,

kappa_site =
 kappa_count/(D_2 m^2)
 +2Gamma_AB Gamma_AC/[m^4(m-1)].                             (2)

For the pattern A,A,B,B,

kappa_site =
 kappa_count/D_2^2
 +2Gamma_AB^2(1/D_2^2-1/m^4)
 +a^2 Gamma_AB/D_2^2.                                       (3)

For the pattern A,A,A,B,

kappa_site =
 {kappa_count+[2-6p(1-p)+6(v-b)/m]Gamma_AB}/(D_3 m).           (4)

For four sites in one population,

kappa_site =
 {kappa_count
  +6(2m-3)v^2/[m(m-1)]
  +[11-(60m-72)p(1-p)/(m-1)]v
  -6b[1-(5m-6)p(1-p)/(m-1)]
 }/D_4.                                                     (5)

These follow by expanding conditional falling-factorial moments. For example, the conditional product of two centered site indicators in one population is

[delta^2-(1-2p)delta-mu(1-p)]/[m(m-1)].

Multiplying this expression by the other population factors proves (2)-(3); the analogous conditional cubic and quartic polynomials give (4)-(5). The accompanying symbolic diagnostic verifies all formulas exactly.

For the actual parameters, m>=32, mu>=18, p<=1/128. Every count fourth cumulant has magnitude at most H4+3mu^2, where H4=max_j E delta_j^4. In (5), the additional numerator has magnitude at most18mu: its v coefficient lies between zero and11, the last term has magnitude at most6mu, and the quadratic-v correction is at most12mu^2/m. The remaining patterns give smaller bounds. Thus all five formulas imply

|kappa_site,partition| <=2(H4+4mu^2)/m^4
                       <=12t p^4/(rho r^2)
                        =12p^4/(rho K r).                  (6)

When partitions are averaged, means stay exactly p and third cumulants simply average. The global fourth cumulant also contains the covariances of the conditional pair covariances. Every conditional off-diagonal pair covariance has magnitude at most2p/B. Bounding each of the three product differences by twice the squared maximum adds at most24p^4/r^2. Therefore

|kappa_4| <=[12/(rho K r)+24/r^2]p^4.                       (7)

This partition-mixture contribution must be included; (6) alone is only the conditional-partition bound.

## 4. Exact leading expansion for a disjoint pair of edges

Let C be the genuine global site covariance matrix, with

C_ii=p(1-p), ||C||<=2p,
|C_ij|<=2p/B for i!=j.

The existing pair-kernel formula proves these inequalities. Write c_e=C_ij for an edge e=(i,j), and w_e=p^2+c_e.

For two disjoint edges e=(a,b), g=(c,d), write

cross_C(e,g)=C_ac+C_ad+C_bc+C_bd.

The exact central-moment expansion is

m4_(a,b,c,d) =
 w_e w_g
 +p^2 cross_C(e,g)
 +p sum_(T subset {a,b,c,d}, |T|=3) kappa_3(T)
 +C_ac C_bd+C_ad C_bc
 +kappa_4(a,b,c,d).                                         (8)

The previous lower-moment calculation gives |kappa_3(T)|<=64p/B^2. Using this, (7), and |C_ij|<=2p/B, the last three terms after the cross_C term have magnitude at most

R = [288/r^2+12/(rho K r)]p^4.                              (9)

The leading w_e w_g is essential. For two distant short pairs its relative coefficient contains the doubled same-population repulsion; replacing it by p^4 would erase the desired positive margin.

## 5. Cross-covariance terms on the parallelogram graph

Consider all pair edges with a fixed ordinary difference, or with a fixed ordinary sum. Let V_label be their site/edge incidence matrix. The full cross-covariance matrix on that label class is exactly

V_label^T C V_label.

A fixed-difference graph has maximum site degree two, so ||V_label||^2<=4. A fixed-sum graph is a matching, so ||V_label||^2<=2. Since these classes partition the edge coordinates in each family, the sum of the two full block operators has norm at most12p.

To restrict to disjoint distinct edges, remove the two diagonal contributions and the intersecting equal-difference chains. The diagonal norm is at most8p. Each intersecting chain entry has magnitude at most

p+6p/B<=3p/2,

and each edge meets at most two such chain neighbors. This costs at most3p. Consequently the disjoint parallelogram cross_C operator has norm at most32p.                                                   (10)

Thus its contribution to (8) costs only32p^3, rather than a coarse order p^2/r.

## 6. Cross-covariance terms on AP-containing four-sets

The following calculation works for every f with ordinary zero vertex degrees, hence for every f in H.

First count a four-set once for each AP triple it contains. For an AP triple T={a,b,c}, let c be its designated remaining vertex and e={a,b}. The associated pair contribution uses e and {c,x}. Summing x outside T and using sum_x f_cx=0 yields the exact identity

Cross_AP_raw(f)
 =2 sum_(T AP) sum_(c in T) f_(T\\{c})
      [(FC)_(c,a)+(FC)_(c,b)]
  -4 sum_(T AP) [p(1-p)+C_ab+C_ac+C_bc]
      [f_ab f_ac+f_ab f_bc+f_ac f_bc].                       (11)

For clarity, in the first term a,b are the two vertices of T other than c.

The map from pair coefficients f to the matrix with entry (c,a) equal to the sum of f_ab over AP completions b has at most three contributions per output entry and at most six output entries per input edge. Its operator norm is therefore at most sqrt(18). The first term in (11) has magnitude at most

2 sqrt(18)||f|| ||FC||_F <=24p||f||^2.

The local AP-intersection graph has maximum degree six, and the bracketed covariance weight has magnitude at most p+6p/B<=3p/2. Its contribution is at most18p||f||^2.

Changing AP multiplicity to the AP indicator costs at most12p: the multiple-AP four-sets have pair-graph degree at most18, and every disjoint cross_C entry has magnitude at most8p/B. The AP/parallelogram overlap costs at most4p, using its degree bound six.

Combining these bounds with (10), the full forbidden cross_C operator satisfies, on H,

|Cross_bad(f)| <=128p||f||^2.                               (12)

The accompanying exact diagnostic checks (11) on rational zero-degree pair vectors; the norm bounds are the symbolic incidence estimates above.

## 7. The factorized forbidden graph and weighted incidence

Let A_bad be the ordinary forbidden disjoint-pair adjacency matrix. Let B_arith be the matrix of ordinary sum and difference labels. Let V be site/edge incidence, and U_(e,z)=1 when e together with z is an AP triple.

The previously established AP-incidence decomposition gives the full-space identity

A_bad = B_arith^T B_arith + U V + V^T U^T + E_graph,
||E_graph||<=40.                                            (13)

The bound40 includes the diagonal, equal-difference chains, local AP intersections, multiple-AP four-sets, and AP/parallelogram overlap. Also ||U||<=sqrt(3n).

For f in H, put g_e=w_e f_e. The lower-moment pair formula and the two color-degree conditions cancel the color-constant terms in Vg. The remaining weighted incidence entries have absolute row sums at most2p and column sums at most4p/B. Therefore

||V diag(w)|_H||<=3p/sqrt(B).                                (14)

Since max w_e<=2p^2, equations (13)-(14) imply

f^T diag(w) A_bad diag(w) f
 <=||B_arith diag(w)f||^2
   +[24sqrt(t)p^3+160p^4]||f||^2.                           (15)

The forbidden graph has maximum degree at most7n. Equations (8), (9), (12), and (15) now give the desired full comparison:

D_bad <= B_w^T B_w + epsilon_D I on H,                       (16)

where B_w=B_arith diag(w) and

epsilon_D =
 (24sqrt(t)+128)p^3 +160p^4
 +[4032/r^2+168/(rho K r)]p^2.                              (17)

We used np^2=r/(r-1/2)<2 for the last row-sum bound. The matrix D_bad contains actual common genuine four-set moments; (16) does not substitute inconsistent independently chosen pair products for those moments.

## 8. Retain the exact arithmetic square residual

For any real pair vector g, let D_d(g) and S_s(g) be its ordinary difference and sum totals. Let

U(g)=sum_e g_e,
Vpar(g)=sum_(i<j)(-1)^(i+j)g_ij.

The cyclic/anticyclic identity from cyclic-anticyclic-arithmetic-bound.md implies that

L(g) =
 sum_e (n-d_e/2)g_e^2
 +[U(g)^2+Vpar(g)^2]/n
 -sum_d D_d(g)^2-sum_s S_s(g)^2
 >=0.                                                       (18)

More precisely, L(g) is n/8 times the sum of the two squared matrix residuals, plus one half of the sum of within-difference squared deviations. This is the universal form with the two unconstrained coefficient corrections retained.

Write L_w(f)=L(diag(w)f). This positive quadratic form is not discarded in the comparison.

The triangular pair kernel obeys

(n-d/2)w_d <=1-tp/8 for every ordinary difference d.         (19)

To check (19), first set w_d^alpha=p^2-alpha K_d with alpha=7p(1-p)/[8(B-1)]. For d<=B, the derivative at zero of (n-d/2)w_d^alpha is nonpositive because (2t+1)alpha<=p^2, and the expression is concave. For d>=B, the bound at B suffices because alpha<=p^2/(2t). Hence its maximum is n(p^2-alpha)=1-q_alpha, where q_alpha>=tp/4 by the existing capacity calculation. The cross-block parity term can increase this maximum by at most n beta_s<=2p, leaving tp/8 when t>=16.

Also w_d>=p^2/2 and tp>1/r. Thus

w_d-(n-d/2)w_d^2 >=p^2/(16r).                               (20)

For f in H, its unweighted total and parity-weighted total both vanish. In the weighted totals U(wf),Vpar(wf), only the triangular-kernel terms remain. Each of their coefficient vectors has squared norm at most2np^2/B, because sum_e K_e^2<=nB/2. Therefore

[U(wf)^2+Vpar(wf)^2]/n <=4p^2||f||^2/B.                     (21)

Combining (18)-(21) yields

diag(w)-B_w^T B_w
 >= L_w + [p^2/(16r)-4p^2/B]I on H.                        (22)

The term L_w is the geometric resource needed to absorb mixed-projection losses away from the selected spatial modes.

## 9. Include the existing cubic and allowed-margin repairs

The reviewed reduction gives

S_final = S0-D_bad+E_repair,

||E_repair||
 <=(86400sqrt(t)+332176)p^3+884736p^4.

It applies to the moderated activation law because the lower moments are unchanged and the counts remain inside the same support interval.

Consequently (16)-(22) imply

S_final >= S0-diag(w)+L_w+gamma(t)I on H,                    (23)

where

gamma(t)/p^2 =
 1/(16r)-4/B
 -(86424sqrt(t)+332304)p
 -884896p^2
 -4032/r^2
 -168/(rho K r).                                            (24)

At K=2^20, rho=1/64, t=2^46, exact rational arithmetic proves

gamma(t) > p^2/(32r).                                       (25)

After multiplying (24) by r, every nonconstant subtractive term decreases with t. The only term involving a square root is proportional to sqrt(t)/(Kt-1/2), which is decreasing by direct cross-multiplication. Thus (25) holds for every t>=2^46 divisible by4.

This parameter check includes the full earlier repair error; no missing O(p^3) term has been omitted.

## 10. Precise remaining comparison

The new lower bound (23) has a positive margin at the desired p^2/r scale, but the operator

S0-diag(w)+L_w

has not been proved positive. In fact the earlier circulant obstruction shows why an additional spatial fourth correction is needed.

A sufficient next statement would bound that operator below by a controlled negative operator on the spatial Fourier frame, plus an error smaller than the margin in (25). The exact spatial-zero-margin correction can then lift those modes. This requires a uniform estimate for all pair coefficients, with cross terms controlled; checking only circulant vectors is insufficient.

The retained leading fourth-moment comparison and the exact arithmetic residual are the completed results of this packet. The averaged mixed/arithmetic comparison remains open, and no completed PSD relaxation or full Erdos30 proof is claimed.

## 11. Reproducibility

verify_weighted_forbidden_comparison.py verifies the four nontrivial population-multiplicity cumulant formulas symbolically, checks the weighted AP identity (11) on exact rational examples, and checks (25) using exact Fraction arithmetic. Its saved JSON is complete stdout.

The incidence bounds, earlier right-inverse construction, and arithmetic residual are mathematical prerequisites explicitly cited above. This packet has not been Lean checked.
