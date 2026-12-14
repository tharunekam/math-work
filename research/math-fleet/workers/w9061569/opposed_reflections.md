# Opposed reflections: spacing-one path support and signed triangle rigidity

Partial research for Erdos552.erdos_552.parts.ii. This is not a proof of the prize statement. It is distinct from the earlier R_0/R_1 consecutive-reflection path theorem: here the two reflections are R_+(x)=-1-x and R_-(x)=1-x. The earlier G25 single-shift and G26 consecutive-reflection results remain in force.

## Finite multiset theorem

Let X be a finite multiset of reals with |x|>2, h>0, n=|X|. Let S_+,S_- count unmatched copies under maximum pairings by R_+,R_-, respectively. Write E=4 sum_X (|x|-h)^2 and Z=sum_X sign(x)(|x|-h). Then for every positive integer m,

    E >= m(m+1)n - [m(m+1)(2m+1)/6](S_+ + S_-).       (1)

A signed strengthening at m=2 is, for every 0<=theta<=6,

    E >= 6n-5(S_+ + S_-)
         + theta*((S_+-S_-)/2 - Z) - theta^2*n/144.     (2)

The same inequality holds with the signed term negated.

Choose maximum matchings on labelled copies of the multiset, one for each reflection. Each vertex has at most one edge of each color. There is no cycle: a cycle alternates colors and R_- R_+(x)=x+2, R_+ R_-(x)=x-2. The union is a disjoint collection of paths including singletons. Every path of length k in vertices has exactly two missing matching incidences, so sum(S_+ + S_-) over that path is 2. Starting at the endpoint of least magnitude, the magnitudes along the path are a,a+1,...,a+k-1, with alternating signs. Indeed on the retained range |x|>2, the two reflections switch signs and alter magnitude by opposite increments of one. Moving along a path without repeating a color therefore continues in the same direction in magnitude. This is valid even for arbitrary choices of equal-value copy matchings.

Let c denote the mean magnitude of a path and delta=c-h. The exact energy is

    E_path = k(k^2-1)/3 + 4k delta^2.

For integer k,m the difference between k(k^2-1)/3 and the affine support m(m+1)k-m(m+1)(2m+1)/3 is

    (k-m)(k-m-1)(k+2m+1)/3 >=0.

Summation proves (1) for arbitrary chosen spectral submultisets, without algebraicity or sign-count assumptions.

## Signed support

At m=2 define B(k)=(k-2)(k-3)(k+5)/3, the nonnegative central support slack, and let z=(S_+-S_-)/2-Z_path.

For k=2l even, the signs alternate. The signed offset sum Z_path is +l if the least magnitude is negative, and -l if positive. In the first case S_+=2,S_-=0; in the second S_+=0,S_-=2. Thus |z|=l-1. At k=2 it vanishes. For k>=4,

    B(k)-6(k/2-1)=(k-2)(k-4)(k+6)/3 >=0.

Therefore the even-path slack pays theta |z| for theta<=6.

For odd k the unmatched incidences are one of each color. The centered signed offsets sum to zero by symmetry, so z=+delta or -delta. If k>=3, completion of the square gives

    4k z^2 + theta^2 k/144 >= theta z

because at k=3 the difference equals (24z-theta)^2/48 and the remaining terms are nonnegative. For a singleton B(1)=4, so

    4+4z^2+theta^2/144-theta z
      = (8z-theta)^2/16 + 4-theta^2/18 >=0

for theta<=6. These bounds hold for either sign of z. Summing the resulting path inequalities establishes (2).

## Transfer to actual minimum-degree graphs

Fix integer j>=0, eta in {0,1}, N=(d+j)^2+floor((d+j)/2)+eta, sigma=2j+3/2. Consider actual simple C4-free graphs of minimum degree at least d. Set alpha_d=(sum_v deg(v)/N)-d, rho_d=tr(A^3)/(Nd), h=sqrt(d), lambda the Perron eigenvalue. Uniqueness of length-two endpoints gives d<=deg(v)<= (N-1)/(d-1)=d+O_j(1), hence d<=lambda<=d+O_j(1). As established in prior work and directly from tr(A^4)=2 sum deg(v)^2-sum deg(v), the nonprincipal energy satisfies

    sum_{mu!=principal} (d-mu^2)^2/d <= N(sigma-2alpha_d+O_j(1/d)).

Here nonprincipal removes exactly one Perron copy. The matrix A^2-J=(d-1)I+diag(deg-d)-L, with L the adjacency matrix of the leave (pairs without a common neighbor). L has nonnegative entries and row sums at most N-1-d(d-1)=O_j(d); hence ||A^2-J||=O_j(d). By the min-max principle for A^2 on the orthogonal complement of the all-ones vector, every nonprincipal |mu|=O_j(h). This includes the possibility of equal absolute eigenvalues: for large d there is only one squared eigenvalue above O_j(d).

The raw energy bounds sum delta_mu^2=O_j(N), delta_mu=|mu|-h, since (|mu|+h)^2/d>=1. The exact signed identity

    mu^3-d mu=sign(mu)*(2d delta_mu+3h delta_mu^2+delta_mu^3)

also holds at mu=0 with sign zero. The last two terms have total absolute magnitude O_j(hN) by the uniform magnitude bound. Since tr(A)=0 and lambda=d+O_j(1),

    Z/N = (tr(A^3)-lambda^3+d lambda)/(2dN)+O_j(1/h)
        = (rho_d-1)/2+O_j(1/h).

Each original edge is in at most one triangle; thus 0<=rho_d<=1+O_j(1/d).

For the transfer of E, discard nonprincipal roots with ||mu|-h|>sqrt(h). There are O_j(N/h), and their total absolute signed deviation is O_j(N/sqrt(h)) by Cauchy. For large d this also discards |mu|<=2. Each deletion changes each unmatched count by at most one; possible self-fixed values of a reflection are among the discarded copies, and any convention for those changes the asymptotic counts by o(N). On the retained range, the ratio between raw and scaled-deviation energies is uniformly 1+O(h^(-1/2)). Consequently the retained E/N is bounded by sigma-2alpha_d+o(1). All errors are uniform over selected submultisets for fixed j,m,theta.

For any selected nonprincipal submultiset of limiting density b, its normalized unmatched counts s_+,s_-, and limiting mean surplus alpha, (1) now gives

    [m(m+1)(2m+1)/6](s_++s_-) >= m(m+1)b-sigma+2alpha.   (3)

No restriction on irreducible factors, regularity or integrality is needed. In particular no positive-density submultiset can be asymptotically closed under both opposed reflections at any fixed offset.

At the nearest bands j=0, apply (2) to the full nonprincipal spectrum. For convergent subsequential limits q=max(s_+,s_-), alpha and rho, put s=s_+,u=s_-. Then

    6-5(s+u)+theta(1-rho+s-u)/2-theta^2/144 <= 3/2-2alpha.

Since 5-theta/2 and 5+theta/2 are nonnegative for 0<=theta<=6, replace s,u by q in the lower bound. This yields

    q >= 9/20+alpha/5 + theta(1-rho)/20-theta^2/1440.    (4)

Optimizing theta=36(1-rho) if rho>=5/6 and theta=6 otherwise gives

    q >= 9/20+alpha/5+9(1-rho)^2/10       if rho>=5/6,
    q >= 17/40+alpha/5+3(1-rho)/10       if rho<=5/6.     (5)

In particular q>=9/20 universally at the nearest bands. Approach to the 9/20 boundary forces alpha->0 and rho->1. This last condition is opposite to the rho->1/2 rigidity of the earlier R_0/R_+ central boundary. The two pairs of reflection matchings are different; the new 9/20 is NOT an improvement to the 1/4 bound for R_0/R_+.

## Complete algebraic boundary control

For d=k^2+1, k>=2, consider the monic integer polynomial

    (X^2+X-d)^7 (X^2-X-d)^7
    (X^2-d)^2 ((X-1)^2-d)^2 ((X+1)^2-d)^2.

It has 40 real roots with multiplicity. All five displayed quadratics are mixed-sign irreducible: their discriminants are 4d or 4d+1 strictly between (2k)^2 and (2k+1)^2. Exact reflected factor multiplicity intersection gives 22 matched copies and 18 unmatched for each reflection, i.e. q=9/20. The first two factor groups give 14 length-two paths (seven of each color), the remaining roots give four length-three paths. No translation of the length-two roots joins a length-three path, since their centers sqrt(d+1/4) and sqrt(d) differ strictly between zero and one half. Exact Newton sums give total raw energy 60+22/d, i.e. mean 3/2+11/(20d). Total root trace and signed deviation are zero. This is a complete algebraic conjugacy control, NOT a graph spectrum; it demonstrates why raw energy and conjugacy alone cannot improve the new leading constant. No full graph existence at the band follows.

The Lean companion checks seven finite arithmetic and sum declarations. The graph/matching extraction and asymptotic transfer are mathematical, not an end-to-end Lean proof. No novelty claim beyond the checked worker history; the unrestricted root remains open.
