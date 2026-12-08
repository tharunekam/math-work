# Short-cycle supersaturation for ALL directions in a dyadic band

Written elementary theorem, not native Lean or stock acceptance.

This removes the linear-incidence restriction in DensitySensitiveShortCycles.md by controlling every degeneracy of the paired path count with complementary divisor sums.

Let X>=2, let D be a set of m distinct integer directions X/2<d<=X, and independently choose k consecutive progression terms in each direction. Sites may lie in the integers or in Z/MZ with M>2(k-1)X. Let s be the union size, B=m/s>=1, H=B k, and tau=max_{d in D} tau(d), where tau(d) is the number of positive divisors. Assume k>=8,

    H^2 >= 256 tau,       k^2 H^2 >= 2^18 m tau^2.               (1)

Let T,Q count actual unoriented simple alternating cycles of respectively three and four distinct rows and sites. Then

    Q + H T >= k^4 H^4 / 24576.                                (2)

This is a short-cycle obstruction for general integer directions, even with repeated intersections. No genuine-multiple assumption or common phase restriction is made.

## Arithmetic overlap budget

Write c_de=|row d intersect row e|, for distinct d,e. In the cyclic setting any two common sites yield an equality of signed index differences times directions, because the possible difference of the products has absolute value at most 2(k-1)X<M. In either setting all common indices in each row are spaced by a multiple of the other direction divided by gcd(d,e). Consequently

    (c_de-1)_+ <= floor((k-1) gcd(d,e)/max(d,e)) <= 2k gcd(d,e)/X.

Group the possible e for fixed d by the exact gcd g|d. There are at most X/g choices in each group. Thus the rowwise bounds

    sum_{e!=d} (c_de-1)_+ <= A := 2k tau,
    sum_{e!=d} c_de(c_de-1) <= U := 8k^2 tau                    (3)

hold. For the second use u=(c_de-1)_+ and u(u+1)<=2u^2 for integer u>=1 (zero if u=0), and sum 8k^2 g/X over g|d. These are bounds for actual intersections and do not require them to be in a common interval.

## Clone sites and count paths

Split sites into clones of degree at most L=ceil(H), as in DensitySensitiveShortCycles.md. There are at most 2s clones, row degrees are still k, and each original row-site incidence determines its clone. In the split graph write h_x for clone degree, S=sum_x h_x(h_x-1), a_r=sum_{x in row r}(h_x-1).

The number N_all of nonbacktracking length-four paths p,x,r,y,q (distinct x,y; p!=r!=q, but p=q permitted) is

    N_all = sum_r a_r^2 - sum_x h_x(h_x-1)^2
          >= (3/32)m k^2 H^2,

by exactly the convexity calculation of DensitySensitiveShortCycles.md: S>=3mkH/8, S/m>=3H, L-1<H. This calculation does not need linearity.

Paths with p=q are at most mU by (3), since they require two different common sites of p and r. Assumption H^2>=256 tau gives mU <= (1/32)m k^2 H^2. In particular the number N of paths with distinct row endpoints is >=(3/64)m k^2 H^2. By (1) this exceeds 2m^2. If N_pq counts these paths per ordered endpoints, the number P of ordered distinct path pairs with identical endpoints satisfies

    P=sum_{p!=q} N_pq(N_pq-1) >= (9/8192) k^4 H^4.             (4)

## Account for all degeneracies in the ORIGINAL site labels

For a path pair p,x1,r1,y1,q and p,x2,r2,y2,q, write x_i,y_i for original sites when comparing equalities; each path has distinct original x_i,y_i. Clone identities are determined by original row-site incidences. We classify as follows, allowing overlaps among the upper bounds for the bad cases.

* Same middle row r1=r2=r. Put V_r=sum_{p!=r} c'_pr, U'_r=sum_{p!=r} c'_pr(c'_pr-1), with c' the split codegrees. Then V_r<=kL, U'_r<=U. For ordered endpoints p,q, the number of paths via r is at most c'_pr c'_qr. Their distinct ordered pairs are at most c'_pr c'_qr(c'_pr c'_qr-1). Sum (even allowing p=q) to obtain (V_r+U'_r)^2-V_r^2 <=2kLU+U^2 per r.

* Different middle rows, x1=x2 and y1=y2 in original sites. Choose r1,r2 and the two distinct common original sites: at most mU choices. The first clones agree because both paths use p there, and the last clones agree because both use q. There are at most L^2 choices for p,q. Bound m U L^2.

* Cross equality x1=y2 in original sites. Choose p,r2 and the two distinct original sites x1,x2 they both contain; at most mU choices. Row r1 is incident to the clone of x1 belonging to p, so there are at most L choices for r1. Row q shares original x1 and y1 with r1. For fixed r1 and x1 there are at most A choices for (q,y1): for each q containing x1, at most (c_{r1q}-1)_+ choices for y1. These choices determine all clone identities. Bound m U L A. The symmetric cross equality y1=x2 has the same bound. This argument uses a clone degree only at p's incidence and does not incorrectly cap the original site's degree.

* After excluding the preceding cases, just x1=x2, or just y1=y2, may hold. In the first case r1,r2,q form a simple triangle with the three distinct original sites. For each triangle there are three choices for the shared site, two orderings of the middle rows, and at most L choices of p at the required clone. The analogous last-site case is bounded likewise. Thus at most 12 L T pairs.

* Otherwise all four original sites are distinct and so are p,r1,q,r2. The pair specifies an actual simple quadrangle in the original incidence graph, with at most eight possible oriented rooted path pairs for any quadrangle. The original incidences determine the clones, so projection introduces no multiplicity here. Bound 8 Q.

These cases cover every distinct ordered path pair, including repeated ORIGINAL vertices despite different clones. Therefore

    P <= 8Q +12L T + m(2kLU+U^2+UL^2+2ULA).

Since L<=9H/8, k<=H and tau>=1, substitution from (3) bounds the last term by 130 m k^2 H^2 tau^2. Indeed the four coefficients after division by m k^2 H^2 tau^2 are at most 18,64,81/8,36. By the second hypothesis (1) this is <=(9/16384) k^4 H^4. Now (4) gives

    (9/16384) k^4 H^4 <=8Q+12LT <=(27/2)(Q+HT).

This is exactly (2).

## Consequences and boundary

The classical elementary bound tau(d)=d^{o(1)} makes (1) hold, for k~X^alpha, B>=X^beta with alpha>0, beta>=0, whenever 4alpha+2beta>1 (m<=X). Thus any such deficient dyadic family forces Q >> X^(8alpha+4beta) or T >> X^(7alpha+3beta). At B>=1 and alpha=1/3-eta, 0<eta<1/12, this gives the previous short-cycle exponents for ALL periods in a dyadic band, not merely prime or pairwise-linear periods. More precisely, if Q=O(X^(8/3-delta4)) and T=O(X^(7/3-delta3)) uniformly at the relevant lengths, then within each band the sufficient length exponent is max(1/4,1/3-delta4/8,1/3-delta3/7)+epsilon, by (2). Disjoint dyadic interval blocks transfer this conditional result to the original all-period matching problem.

For the arbitrary-phase modular child, partition any direction set into at most 1+floor(log_2 n) dyadic bands. If m>b s, one band has m_i>b s/(1+floor(log_2 n))>= b s_i/(1+floor(log_2 n)). For polynomial b this loses only logarithms. Apply (2) with that band's X, or its bound X<=n, and with its actual density, provided (1) holds. At polynomial k,b and 4alpha+2beta>1 the hypotheses follow uniformly (using the actual density and m_i<=n), so the same density powers hold with subpower losses in n. This last dyadic argument does NOT cover arbitrary b=1 modular Hall deficiency across all bands, since a selected band's density may be below one.

Uniform arithmetic upper bounds for the simple cycle counts at these exponents are still missing. This is a necessary obstruction and a generalization of the prior linear theorem, not an unconditional polynomial saving, modular j=3 proof, or prize solution. The checker exercises the repeated-codegree and original-site-crossing terms; finite checks do not prove asymptotic claims.
