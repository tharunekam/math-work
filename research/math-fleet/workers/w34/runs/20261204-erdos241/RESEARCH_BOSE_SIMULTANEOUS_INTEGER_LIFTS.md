# Integer sums and lift densities for an entire fixed Bose quotient

Worker w34, Erdos 241. Fix d>=2 and let prime powers q tend to infinity with d dividing q^3-1. Let k=F_q, E=F_(q^3), choose a generator g of E^times and a degree-three element theta with minimal polynomial m. Write L=q^3-1, M=L/d, and H=<g^M>. For x in k define a canonical integer a(x) and a lift digit j(x) by

    e(x) = least nonnegative log_g(theta-x) = a(x)+M j(x),
    0<=a(x)<M,   0<=j(x)<d,   u(x)=a(x)/M.

Select any subset U whose selected canonical integer values form a B3 set, allowing repeats in the definition of a triple. A choice of one label per attained integer suffices: for each nonidentity kernel scalar kappa the equality x-kappa y=(1-kappa)theta is impossible if kappa lies in k, and otherwise determines at most one ordered pair in k^2. Thus altering O(d) labels makes the selected map injective. Distinct triples of labels on different configuration rows then represent distinct integer multisets.

The geometric input is the arbitrary-character estimate on the simultaneous S_3 splitting cover in Git blob bc0e3a8a86a34d7e90abc0db20291686b4fef465 for odd characteristic and in Git blob f3318330f2c73344070af3757aba3af0b861ca83 for characteristic two. In the latter case the argument works for arbitrary extension-field characters in the free slots: the pointwise isolating inertia is taken at a simple zero of just one coordinate, and each third slot is unweighted. It therefore covers full-log characters as well as projected-height characters. This companion records what it additionally forces in the digits discarded by integer compression. It is a written mathematical derivation.

For an input split monic cubic f, the ensemble orders the roots in all rows g_kappa=m+rem_m[kappa(f-m)] for kappa in H. Its measure is uniform on these simultaneous ordered splittings. The input row is unrestricted under the leading term of the three-coordinate estimate. Each of the other d-1 rows can be tested by arbitrary extension-field multiplicative characters in its first two slots, leaving its third slot unweighted. If any of those characters is nonprincipal, the average tends to zero, uniformly in bounded input weights. If all are principal, the main term is the product of the three empirical input-weight means. These are the two conclusions of the preceding splitting-cover argument. Any row can serve as input because the affine transformations f to g_kappa compose by multiplication of kappa. Distinct rows have different complete root multisets since their nonzero evaluations at theta are distinct. This suffices for the integer B3 application once the projected integer labels are injective.

## The full lifted height law

The full height is e(x)/L=(j(x)+u(x))/d in [0,1). Each fixed nonzero Fourier mode is a nontrivial character of E^times for q sufficiently large. By Katz's degree-three line estimate, the full height over all labels converges weakly to Haar measure. Along a subsequence the kept empirical submeasure also converges. Denote its scaled density in lift j by p_j(u), so the limiting kept mass of a compressed-height interval J inside lift j is

    (1/d) integral_J p_j(u) du,          0<=p_j<=1.

These densities exist by domination by the uniform all-label limit. Apply the simultaneous character estimate to every fixed Fourier tuple in the 2(d-1) free response full heights. Insert any prescribed keep status and any continuous test of the individual full height in each input weight. The normalized full joint limiting measure on those 2d+1 slots is the product of their individual laws, with independent Haar in the free response slots and arbitrary empirical keep marks on the input. This follows first for Fourier products and then for continuous tests by uniform approximation. It is enough here to prescribe marks on just one row at a time.

Index H by n in Z/d using kappa=g^(Mn). The full sum of the heights in row n is congruent modulo one to the source sum plus n/d (choosing row zero as source). Consequently the third response full height is the fractional part of the source sum plus n/d minus its two free response heights. The limiting joint measure on free slots is dominated by Lebesgue measure; all finitely many height cuts, affine carry boundaries and proper interval endpoints have zero mass. The same limiting formulas therefore hold when all the dependent slots are restricted by such tests.

## No carry on a local compressed window

Fix an interior common Lebesgue point u of the d functions p_j. Take a centered interval J of width w<1/3 contained in (0,1). On configurations with ALL compressed heights in J, the modular sum equality forces exact equality of the ordinary sums of the compressed heights, because both sums lie in an interval of width 3w<1. Multiplying by the integer M gives exact equality of the canonical integer sums. Thus at most one of the d rows can have all its labels kept.

Choose arbitrary digits j_(n,1),j_(n,2),j_(n,3) on every row with

    sum_i j_(n,i) = s+n (mod d)          for every n,

for any fixed s mod d. Restrict further to these digits. In the limiting free-slot integration all their d-ary digit weights are 1/d. For a response row, with its two free compressed heights v_1,v_2, the third prescribed height is S-v_1-v_2 on the event under consideration, where S is the ordinary source sum. The congruence and the prechosen digit sums ensure that whenever S-v_1-v_2 lies in J, this is exactly the required response digit and height. Thus the fixed-pattern uncolored mass of this event in the q-limit is

    d^(-(2d+1)) c_d w^(2d+1),

where c_d is the integral over the unit cube in the 2d+1 free compressed coordinates of the product, over response rows, of the indicators that (sum of the three source coordinates minus the two free response coordinates) lies in [0,1]. It is positive by a small cube around the center. This constant depends only on d, not on the digits or J.

In the same fixed-pattern test prescribe all three source labels kept. In the integral this multiplies the source factors by p_(j_(0,i)) at their respective compressed heights. Replacing them by their values at u makes an absolute error bounded by

    d^(-(2d+1)) w^(2d) sum_(i=1)^3 integral_J |p_(j_(0,i))(v)-p_(j_(0,i))(u)| dv.

Divide by the positive uncolored mass. For q tending to infinity first and w tending to zero second, the probability of fully keeping this row conditional on the fixed pattern tends to the product of its three p_j(u). Repeating with every row as source gives all d conditional probabilities for the same event. Their sum is at most one at every finite stage. Hence, for every admissible digit pattern,

    sum_(n in Z/d) product_(i=1)^3 p_(j_(n,i))(u) <= 1.

Each row's digit triple could be chosen independently apart from its required sum. Maximizing those d terms separately gives the pointwise restriction

    sum_(t in Z/d) max_(i+j+k=t) p_i(u) p_j(u) p_k(u) <= 1.              (2)

All input coordinates in the maximization may repeat; the bounds include repeated-label configurations. No independence of arbitrary keep marks on different rows was assumed.

## Coefficient and stability consequences

Let p(u)=d^(-1)sum_j p_j(u) and P(u)=max_j p_j(u). In each term of (2), choose a maximizing digit for both the first and the second digit and fill the third uniquely. It follows that

    d P(u)^2 p(u) <= 1,     hence d p(u)^3 <= 1                         (3)

almost everywhere. Near the local threshold d p(u)^3>=1-epsilon with p(u)>0 one has P(u)<=p(u)/sqrt(1-epsilon). At exact equality every lift density coincides. These are restrictions on the unresolved lift digits hidden by the integer compression.

Integrating (3) over any fixed interval J gives a retained-label count at most (d^(-1/3)|J|+o(1))q by subsequence compactness. Thus for any ambient interval of length N whose normalized endpoints in [0,1] converge and whose N/M tends to w>0,

    limsup |a(U) in that interval|^3/N <= w^2 <= 1.

If the local lift profiles take only values zero or one almost everywhere, then (3) gives p(u)<=1/d wherever there is any retention, hence everywhere. This stronger bound is attained within that class by keeping the original exponents e(x) in [0,M): these agree with their compressed integers, and the original exponents are modular B3 since equality of their products at theta forces two monic split cubics to coincide. Katz's line equidistribution gives the limiting density 1/d. More generally, if j is selected by a deterministic measurable rule on the limiting lift-height law and the empirical marks converge to its indicator density, this bound applies. In particular the convergence is automatic for any fixed full-height cut with boundary of Lebesgue measure zero, by the all-label height equidistribution. An arbitrary measurable prescription evaluated pointwise on finite rational heights need not have the expected limit. These conclusions concern this construction.

The geometric constants and d remain fixed throughout. This note neither asserts a uniform rate for growing d or shrinking relative interval width, nor characterizes the extremal profiles of arbitrary integer sets.
