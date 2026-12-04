# The spatial fourth-moment construction violates a missing-difference localizer

This ordinary proof identifies a specific inequality satisfied by every actual Sidon set and violated by the explicit positive pair moment matrix of degree-four-spatial-completion.md. It shows exactly where that construction ceases to be feasible when the next constraints are added.

## 1. The inequality

For t=2^(2j), j>=40, use the parameters and the explicit real spatial correction of degree-four-spatial-completion.md. Put

P_2=sum_(0<=i<n-2) X_i X_(i+2).

Let c be the Euclidean-unit cosine wave at frequency k=t on the even parity circle of N=tm sites, extended by zero to the odd sites. Thus

c_(2u)=sqrt(2/N)cos(2pi u/m), c_(2u+1)=0,
ell=sum_i c_i X_i.

Every consecutive m even sites cover one full period, so the sum of c on each population vanishes at every partition offset. Its squared norm on each even population is 1/t, its norm on an odd population is zero, and ||c||_infinity<=2/sqrt(n). Its block-averaging eigenvalue is theta_t=0.

For the explicitly constructed fourth moments L, we prove

L[(1-P_2)ell^2] < -t p^2/2.                                 (1)

For an actual Sidon set, P_2 is either zero or one. Therefore (1-P_2)ell^2 is nonnegative. Moreover it equals [(1-P_2)ell]^2 on the Sidon Boolean variety. The equality follows from P_2^2=P_2, obtained by multiplying out and dropping forbidden collisions. Multiplication by ell^2 has total degree at most six. Thus (1) obstructs a degree-six positive extension in the Boolean-equality encoding. If the alternate degree-four relaxation explicitly imposes the inequality P_2<=1 with all affine-square localizers, it detects the same failure directly.

## 2. The original genuine sampling law

Write E0 for the genuine moderated activated-transfer law before any AP or four-set repair. The fixed-difference mean satisfies

R=E0 P_2=(n-2)w_2<=1,
1-R<=1-(n-2)p^2(1-2/r)<=21/(10r).                         (2)

The lower bound on w_2 is (3) in degree-four-spatial-completion.md. The last scalar inequality follows from np^2=r/(r-1/2), or from the exact diagnostic.

For any partition and its counts R_j, the conditional mean of ell is zero and

b_R=E0[ell^2 | partition,counts]
   =(1/t)sum_(j even population) a(R_j),
a(R)=R(m-R)/[m(m-1)].

Since total even count is fixed, expansion at mu=mp gives

b_R=mu(m-mu)/[m(m-1)]
    -sum_(j even population)delta_j^2/[t m(m-1)].

For the sparse transfer counts, the squared amplitudes obey A_Z^2<=2t sigma^2/rho and A_Y^2<=2t nu/rho. Each transfer vector has only two nonzero entries. Hence

sum_(j even population)delta_j^2
 <= ||Z||^2/2+2||Y||^2
 <=(2t sigma^2+8t nu)/rho
 <=5t mu/rho.

It follows uniformly that

b_R>=E0 ell^2 -5mu/[rho m(m-1)] >= E0 ell^2-p^2,
E0 ell^2 <= p m/(m-1) <= (101/100)p.                       (3)

Next condition also on the inclusion of both endpoints of one pair e=(i,i+2). In any population containing s forced endpoints, s<=2, the remaining selection is a uniform (R_j-s)-subset of m-s sites. Its sampling coefficient a' satisfies

a(R_j)-a'<=2s/m.

Indeed the complement factor (m-R_j)/(m-1) increases when its denominator is replaced by m-s-1. The success-fraction loss is s(m-R_j)/[m(m-s)], giving the stated bound for m>=8.

Removing s sites from a zero-sum population wave and then centering the remaining vector loses squared norm at most

4s/n + 4s^2/[n(m-s)].

Across the affected populations these losses total at most24/n. The sampling-coefficient losses cost at most 4/(tm)=8/n because each affected population had squared wave norm at most1/t. Conditional mean squares are nonnegative. Therefore

E0[ell^2 | partition,counts,X_e=1] >= b_R-32/n
                                    >= E0 ell^2-p^2-32/n.  (4)

Multiply (4) by the conditional inclusion probability of e, sum over e, and average the partition and counts. Using (2), (3), R<=1, and 1/n<p^2 gives

E0[(1-P_2)ell^2] <= [21/(10r)](101/100)p +64p^2.           (5)

## 3. Edits before the spatial correction

Passing from the genuine moments to the original support- and margin-repaired moments changes (5) by at most 16384p^2. Here are explicit absolute bounds.

In P_2 ell^2, the cubic terms arise from the diagonal part of ell^2, and from a pair in ell^2 sharing one endpoint with e. For each e there are at most three AP completions in the diagonal term, and at most six AP pair positions in the intersecting-pair term. The AP edit is at most4p^3 per entry; the dense cubic edit is at most72p^3/(N-4). Use |c_i c_j|<=4/n, sum_i c_i^2=1, and at most 2n intersecting positions per e. Including the factor two in the off-diagonal part, the total cubic cost is below4096p^3.

On disjoint positions, the forbidden graph has row degree at most7n, |m_Q|<=6p^4, and there are fewer than n choices of e. Thus the deleted fourth moments cost at most336n p^4. The dense allowed-margin edit is at most3240p^4/(N-183)<=7000p^4/n per position. Since sum_(i<j)|c_i c_j|<=n/2, its cost is at most7000n p^4.

The total is below16384p^2 because np^2<2 and p<=1/256. The site-linear second moment E ell^2 is fixed throughout.

Writing L_base for the pre-spatial repaired moments, we obtain

L_base[(1-P_2)ell^2]
 <=[21/(10r)](101/100)p +(64+16384)p^2
 <(9/4)t p^2.                                               (6)

The last constant comparison is checked exactly at the smallest parameter t=2^80 and improves along the stated sequence.

## 4. The positive contribution to P_2 ell^2 from the spatial correction

Let D be the pair vector of the n-2 lag-two edges, and let Cpair_ij=c_i c_j for i<j. Their norms are at most sqrt(n) and one respectively. The change in L[P_2 ell^2] produced by eta is

2 <D,G(eta) Cpair>.

Because every color-specific third margin of eta is zero, G(eta) annihilates H perpendicular. Thus both D and Cpair may first be projected onto H.

For a bounded zero-color-sum wave v, let a_v(i,j)=v_i v_j. Its degree toward the opposite color is zero, and its same-color degree is -v_i^2. The complete-graph incidence estimate gives

||a_v-P_H a_v|| <= ||(v_i^2)_i||/sqrt(N-2) <=2.

Hence

|q_v(P_H D)-q_v(D)|<=2sqrt(n),
|q_v(P_H Cpair)-q_v(Cpair)|<=2.                            (7)

Every vector v used in the spatial completion has both parity spectra in frequencies <=2M and squared norm either n/8 or n/4. Its cyclic lag-two correlation is at least cos(4pi M/N)||v||^2. Removing the two wrap edges costs at most two. Since pi<4, the elementary cosine bound gives cos(4pi M/N)>=99/100 at the actual parameters. Equation (7) now proves

n/10 <= q_v(P_H D) <=2n.                                   (8)

For every v,

q_v(Cpair)=[<c,v>^2-sum_i c_i^2 v_i^2]/2 >= -1/2.

Consequently q_v(P_H Cpair)>=-3. For each of the two polarized vectors v_plus,v_minus constructed from the pair of site modes c and b, b!=c, their c coefficient is plus or minus sqrt(n)/4. Therefore

q_v(P_H Cpair)>= n/32-3 >=n/33.                             (9)

Their individual weights are 128p^2 theta_b/n^2 because theta_c=0. The trace of T on all site modes is 2t. Removing the two constant modes and bounding the omitted tails of (12) in degree-four-spatial-completion.md gives

sum_(b in A)theta_b >=2t-2-t^2/(2M)>=15t/8.                 (10)

For the tail estimate, there are four real modes per positive frequency below Nyquist, two on each parity circle, and sum_(k>2M)1/k^2<=1/(2M). The Nyquist endpoint only reduces this count.

Combining (8)-(10), the positive rank forms from (4) in the completion obey

2 sum_v lambda_v q_v(P_H D)q_v(P_H Cpair)
 >= [512/330]p^2(sum_(b in A)theta_b) -12nS.                (11)

Here the negative term bounds all other rank forms using (8) and q_v(P_H Cpair)>=-3. The total spatial weight obeys S<=4096p^2 Mt/n^2.

To pass from rank forms to the actual common four-tensor, use the bilinear operator version of the spatial construction. Its residual on H has absolute operator norm at most

2Lambda + S + (7n+61440)S <=11nS.

The extra S upper-bounds the nonnegative pair-diagonal term in the raw rank identity. The other terms respectively control the shared-vertex contraction, forbidden mask, and exact allowed-margin repair.

Since ||D|| ||Cpair||<=sqrt(n), the actual increase satisfies

2<D,G(eta) Cpair>
 >= [512/330](sum_(b in A)theta_b)p^2
    -12nS -22n^(3/2)S
 >(11/4)t p^2.                                              (12)

The exact scalar diagnostic uses the integer upper bound ceil(sqrt(n)) in the last cost. At t=2^80, the resulting lower bound divided by t p^2 exceeds three. The coarser 11/4 follows directly; all relative errors decrease on the infinite parameter sequence.

## 5. Consequence and reproducibility

Subtracting (12) from (6) proves (1). Strictness persists under any sufficiently close rational approximation used to rationalize the original construction.

This identifies an explicit missing-difference affine-square constraint that the degree-four Boolean-equality moments violate. It does not establish an upper bound on actual Sidon sets. A proof using the strengthened system would still have to rule out every possible feasible moment construction at the proposed size.

verify_missing_difference_localizer.py checks the scalar budgets at t=2^80,2^82,2^100 with exact integer and Fraction arithmetic. The general conditional-variance and operator arguments above establish the estimates without enumerating the enormous site sets. This packet is ordinary mathematics and awaits independent review and Lean formalization.
