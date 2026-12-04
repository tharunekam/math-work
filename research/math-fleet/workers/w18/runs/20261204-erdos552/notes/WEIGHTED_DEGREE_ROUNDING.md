# Integer degree rounding and exceptional-degree budgets for unrestricted near-square graphs

2026-12-04 UTC, w18 generation 5. This is an unconditional paper result about arbitrary C4-free graphs, with an exact computational cross-check. It is not an exact root proof or a new Lean certificate. We do not assert priority over all published extremal results.

## 1. Weighted degree rounding, without regularity or a geometric host

Let G be a simple C4-free graph on N vertices, with degree vector g, adjacency A, defect adjacency E (zero diagonal, off-diagonal 1 for zero codegree), minimum degree delta, and mean degree mu. Put

    K = max_v (g_v - 1 + deg_E(v)).

For delta >= 2, the exact local defect identity gives the refined estimate

    K <= N - 2 - delta(delta-2).                                      (1)

Indeed deg_E(v)=N-1-sum_(u~v)(g_u-1), so g_v-1+deg_E(v) <= N-2-g_v(delta-2). This is sharper than separately maximizing the two terms. For every zero-sum real vector x, the checked identity A²=J+diag(g-1)-E implies

    ||Ax||² = sum_v (g_v-1)x_v² - 2 sum_{uv in E} x_u x_v
            <= sum_v (g_v-1+deg_E(v)) x_v² <= K ||x||².                (2)

The inequality uses -2ab <= a²+b² on each undirected defect edge. No assumption that A and E commute is made. This is essential in light of generation 4's genuine irregular global maximizers.

Choose an integer baseline b>=1 with g_v>=b-L for a nonnegative integer L and mu=b+epsilon>=b. Write f=g-b, x=f-epsilon*1, and n_k=|{v:f_v=k}| for k>=1. Denote h=N-b², and [z]_+=max(z,0). Every v of degree b+k satisfies the exact row identity

    (Ax)_v = N-1-(b+k)(b-1+epsilon)-deg_E(v).

Consequently, for its positive class k,

    (Ax)_v <= -G_k,   G_k=(b+k)(b-1+epsilon)-(N-1)
                        = -h+(k-1)(b-1)+(b+k)epsilon.

We only square this upper bound when G_k>0. Let P=sum_(f>0) f and M=sum_(f<0) (-f). Since epsilon>=0, M<=P, while sum_(f<0) f²<=L M. Hence

    ||x||² = sum_v f_v² - N epsilon²
           <= sum_(k>=1) n_k k(k+L) - N epsilon².

Combining with (2) proves the weighted positive-class inequality

    sum_(k>=1) n_k [G_k]_+²
      <= K (sum_(k>=1) n_k k(k+L) - N epsilon²).                     (3)

In particular (3) holds with the final nonpositive term omitted. It is a global restriction on the entire degree histogram, not merely a pointwise Moore bound. For any irregular graph with mu>=b, some positive degree class must exist. At least one such k must have [G_k]_+² <= K k(k+L), since otherwise the weighted sum is strictly larger on the left.

### Exact regularity window on the low side of a square

Suppose N=b²-H with H>=0 and (b-1)²>4K(1+L). For k>=2 we have G_k>= (k-1)(b-1)>=k(b-1)/2 and k(k+L)<=k²(1+L). Thus every k>=2 contributes strictly positively to the difference between the sides of (3) with the variance term omitted. If a positive class exists, n_1 must be positive and necessarily

    (H+(b+1)epsilon)² <= K(1+L).                                    (4)

If H²>K(1+L), an irregular graph of mean at least b is impossible. The only possible mean-at-least-b witness is b-regular. This is an *average-degree* rounding result: the hypothesis is delta>=b-L, not delta>=b. In particular for any fixed C>=0 and 0<eta<1, for all sufficiently large integers b and orders N=b²-floor(eta b), every C4-free graph with delta>=b-C and mu>=b is b-regular. Formula (1) gives K=O_C(b), so both strict hypotheses hold eventually. The result also applies uniformly for H larger than a C-dependent multiple of sqrt(b), while H=O(b). No existence of the resulting regular graph is implied.

For the narrow window H=O(sqrt(b)), (4) bounds mu-b by O_C(b^-1/2), much sharper than the classical local/global scalar two-path estimate, which by itself permits a fixed positive mean surplus at these orders.

### Uniform second-order sawtooth for constrained near-square orders

Let b=floor(sqrt N), N=b²+lambda b with 0<=lambda<=2+1/b, and delta>=b-C with fixed C. For large b, the Moore bound gives max degree<=b+U for some constant U depending only on C, and (1) gives K=O_C(b). If mu>=b and a positive class exists, let Hplus be its total count. Each positive class has G_k>=-lambda*b+(b+1)epsilon, while sum n_k k(k+C)<=U(U+C)Hplus. Therefore (3) implies

    mu <= b+lambda + O_C(b^-1/2).

Apply (4) at baseline b+1 (with lower loss C+1), noting N<(b+1)². If the mean exceeds b+1, it is at most b+1+O_C(b^-1/2). Together, for the constrained maximum whenever a witness exists,

    mu <= b + min(lambda,1) + O_C(b^-1/2).                            (5)

This improves the second-order scalar bound (lambda+1)/2 by |lambda-1|/2 away from lambda=1. Moreover if (b+1)²-N is greater than the explicit square-root threshold, any graph with mu>=b+1 must be (b+1)-regular. These results are conditional on the fixed minimum-degree band. They are not assertions about the unrestricted Turan function. Ma and Yang, "Upper bounds on the extremal number of the 4-cycle" (2023, https://doi.org/10.1112/blms.12810), obtain related second-order upper bounds for the unrestricted extremal problem; we have not established literature novelty of the present constrained inequalities.

## 2. An exact bound on the top degree class at N=q²-1

Let q>=5 be an integer and let G have N=q²-1, delta>=q-1, and mean>=q. The checked local bound gives q-1<=g_v<=q+2. Write l,m0,m1,t for the class sizes at degrees q-1,q,q+1,q+2 respectively, and S=sum g_v-qN=m1+2t-l>=0.

For a vertex x in the top class X (degree q+2), the exact local identity with d=q-1,r=3q-4 yields

    deg_E(x)+sum_(u~x)(g_u-(q-1))=2.                                 (6)

Hence x has at least q neighbors of degree q-1. For t>0 let I count incidences between X and the low class Y. I>=qt. With a_y=|N(y) intersect X|, C4-freeness gives sum_y a_y(a_y-1)<=t(t-1), because each ordered pair in X has at most one common neighbor. By Cauchy,

    I² <= l sum_y a_y² <= l (I+t(t-1)).

Dividing by positive I and using I>=qt gives I<=l(1+(t-1)/q). Therefore

    l >= q²t/(q+t-1),  S <= N+t-2l,
    S <= N+t - 2q²t/(q+t-1).                                       (7)

The middle bound uses m0=N-l-m1-t=N-2l+t-S>=0.

This proves **t<=q**, by a separate exact combinatorial argument:

* S>=0 gives l<=2N/3, because m1+2t<=2(N-l). Equation (7) first gives t<2(q-1).
* S>=0 also gives l<=(N+t)/2. Substituting in (7) yields
  0 >= 2q²t-(q+t-1)(q²-1+t) = (t-(q+1))((q-1)²-t).
  Since t<2(q-1)<(q-1)² for q>=5, it follows that t<=q+1.
* If t=q+1, both bounds force l=q(q+1)/2, S=0, m0=0, and I=qt. But (6) and the absence of degree-q vertices imply each top vertex has at most one non-low neighbor: every non-low neighbor costs at least 2 in (6). Thus I>qt, contradiction.

The result is unrestricted within the specified minimum-degree and mean constraints: no maximality, regularity, field or host is used. In particular the degree-(q+2) class of any genuine generation-4 constrained maximizer has density O(1/q). If t=q, (7) gives S<=q²-1+q-2q³/(2q-1)<q/2; the generation-4 subfield competitor at q=s³ for s>=8 has S=(s-2)(s²-1)>q/2, so every global maximizer on those orders has t<=q-1.

The checked nonregular commutator supplies an additional geometric restriction on each such exceptional vertex x. For every y,

    |N_A(x) intersect N_E(y)|
       = |N_E(x) intersect N_A(y)| + (g_x-g_y)(1-A_xy).

By (6), the first term on the right is between 0 and 2. In particular for a nonadjacent low y it forces between 3 and 5 of the neighbors of x to lie in the defect neighborhood of y; for a nonadjacent degree-q y the corresponding interval is [2,4]. These are mandatory crossing incidences even when E has no clique decomposition. They give constraints for future global classification but do not show that the top degree class is empty.

## 3. Edge-surplus upper bound at q²-1 and comparison to the lower construction

With b=q,L=1, (1) gives K<=4q-6. Put epsilon=S/N. The weighted inequality (3) becomes

    m1(1+(q+1)epsilon)² + t(q+(q+2)epsilon)²
       <= (4q-6)(2m1+6t - N epsilon²).

For q>=23, q²>6(4q-6); hence a positive surplus needs m1>0, and after moving terms we obtain

    (1+(q+1)epsilon)² <= 8q-12,
    e(G)-qN/2 <= N( sqrt(8q-12)-1 )/(2(q+1)).                       (8)

The upper bound is O(q^(3/2)), whereas the previous scalar degree-sum inequality permits O(q²). Generation 4 supplies Omega(q) surplus on q=s³, so the gap is now O(q^(3/2)) versus Omega(q). Neither bound settles the leading surplus order. In particular, this is not an obstruction to a witness of minimum degree q-C at these or all other orders: the mean constraint is much stronger than the root's minimum-degree threshold, and one cannot infer the former by maximizing edges without a suitable competitor.

## 4. Independent computational checks and scope

The accompanying exact-integer JavaScript program enumerates every labeled simple graph on 2 through 6 vertices, checks codegrees by distinct two-path endpoints, evaluates the signed local inequality and the centered matrix norm by direct adjacency-vector multiplication, checks the weighted bound and the exact square rounding implication, and verifies the exceptional-class incidence inequality on eligible graphs. A separate integer scan tests every potential top-class cardinality up to the first-stage bound for q=5,...,1024, including the equality exclusion. Binary-field examples at q=8,16,32,64 give direct two-path and degree checks, including the prior q=64 subfield competitor. The finite checks are sanity checks, not proofs for all orders. The paper proofs above do not require them.

The eight previous Lean helper modules remain unchanged. No new kernel theorem, independent external-agent review, official root verdict or submission is asserted. The unresolved work is to turn global constrained degree information into an obstruction for arbitrary fixed additive loss, or find an independent all-orders construction. The square-side mean threshold and exceptional-class bound constrain one regime but do not resolve the root.
