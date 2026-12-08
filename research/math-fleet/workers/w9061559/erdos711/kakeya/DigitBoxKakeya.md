# Mixed-radix digit boxes: polynomial expansion for arbitrary independent phases

2026-12-08. Written elementary proof. This is a restricted direction family, not a solution of the unrestricted matching problem or the open modular child. No historical novelty or Lean/stock acceptance is claimed.

## 1. A finite-field directional inequality with explicit constant

Let p be prime, h>=1 and r=h+1. Suppose S in F_p^r contains a full affine line with normalized direction (v,1) for each v in V subset F_p^h, m=|V|>0. Put D=floor((p-1)/2), N=binom(D+r,r), and T=ceil(p^h/m). Then

    |S| >= N/T >= p m/(2^(r+1) r!).                         (1)

To see this, for w in F_p^h use the invertible shear (y,z)->(y+zw,z). It sends direction (v,1) to (v+w,1). Take T independent uniform shears. The expected fraction of covered normalized directions in the union of the sheared copies is 1-(1-m/p^h)^T >= 1-exp(-1)>1/2. Some choices therefore give a union S' with >p^h/2 directions and |S'|<=T|S|.

If |S'|<N, linear algebra gives a nonzero polynomial F in r variables of total degree at most D that vanishes on S'. Let e be its actual degree and F_e its nonzero leading homogeneous part. On every contained full line F restricts to a univariate polynomial of degree <=D<p with p roots, so F_e(v,1)=0 in every covered direction. The dehomogenization F_e(v,1) is nonzero: distinct monomials in a homogeneous polynomial have distinct exponent vectors in the first h variables. A nonzero h-variable polynomial of degree e has at most e p^(h-1) roots in F_p^h, by induction using its leading coefficient in the last variable and the univariate root bound. This is <=p^h/2, a contradiction. Thus |S'|>=N. Since T<=2p^h/m and D+1>=p/2, N>=p^r/(2^r r!), which proves (1). The argument includes p=2 (D=0).

## 2. Exact no-carry lifting of integer progressions

Choose radices B_0,...,B_(h-1)>=2, weights w_0=1, w_(i+1)=B_i w_i. Represent each selected positive integer direction d as

    d = a_d w_h + sum_(i<h) v_(d,i) w_i,

where a_d is nonzero modulo p and the v_(d,i) are signed integers, with (p-1)|v_(d,i)| < B_i. One chosen representation per distinct integer d is enough. The normalized field direction is v_d/a_d in F_p^h. Let mu be the largest multiplicity of such a direction among the chosen integer directions. Define

    g_d = product_(i<h) (1 - (p-1)|v_(d,i)|/B_i).

For arbitrary independent starting integers x_d suppose A contains the p terms x_d+j d, 0<=j<p, of every selected progression. (Longer rows can be truncated.) Then, with m the number of selected directions and g=min g_d,

    |A| >= [p/(2^(r+1) r! mu)] sum_d g_d
         >= p g m/(2^(r+1) r! mu).                          (2)

Every integer x has a unique mixed-radix expansion x=z w_h+sum_(i<h) y_i w_i with 0<=y_i<B_i and z in Z, even for negative x. Choose a common translation t uniformly from {0,...,w_h-1}. For the initial integer x_d+t its lower digit vector is uniform on the product of digit ranges. It is good if 0<=y_i+j v_(d,i)<B_i for all 0<=j<p and all i. For each coordinate exactly B_i-(p-1)|v_(d,i)| initial digits are good. Thus the probability of a good row is exactly g_d. One translation has at least sum_d g_d good rows.

For every good row the mixed-radix expansion of x_d+t+j d has lower digits y_i+j v_(d,i) and top coordinate z+j a_d, without carry or borrow; uniqueness proves this simultaneously for all j. Reduce all the digits and top coordinate of each site of A+t modulo p. The image S has at most |A| elements, and each good row maps to a full affine line because a_d is nonzero in F_p. At least (sum_d g_d)/mu distinct normalized directions occur. Apply (1), giving (2). There is no independence assumption between the goodness events for different rows: only the expectation is used.

In particular if (p-1) sum_i |v_(d,i)|/B_i <=1/2 for all d, then g_d>=1/2 by the elementary product inequality. Hence every subfamily of the original rows has union of size at least

    p m/(2^(r+2) r! mu).

Hall gives distinct representatives at common length p whenever p>=2^(r+2) r! mu. Both bounds concern all integer starts and all subsets, including an adversarial Hall witness.

## 3. An explicit super-sparse-exponent family

Fix h>=3, r=h+1 and let p tend to infinity through primes. Write C_r=2^(r+2)r!, J=floor((p/C_r)^(1/h)), Q=pJ-1, and take a common radix B=2h(p-1)Q+1 (for sufficiently large p, J>=1 and Q>=1). Consider all the directions

    d = B^h + v_0 + v_1 B + ... + v_(h-1) B^(h-1),
    0<=v_i<=Q.

They lie in (n/2,n] for n=2B^h, since Q<B-1, and are distinct. Every v_i mod p occurs exactly J times, so normalized direction multiplicity is exactly J^h<=p/C_r. The good probability condition holds for every row. Therefore p terms suffice for matching arbitrary independent translates of ALL (pJ)^h directions, not merely typical phases or a chosen subset.

For fixed h, n is of order p^(2h+1) and m=(pJ)^h is of order p^(h+1), with constants depending on h. Thus sufficient length is O_h(n^(1/(2h+1))) and common interval width O_h(n^(1+1/(2h+1))). For example h=4 gives width O(n^(10/9)) for a family with cardinality of order n^(5/9); the earlier generic sparse-direction length based on m^(1/3) has exponent 5/27, strictly larger than 1/9. This is an improvement on that sufficient estimate, not a lower bound on the optimal exponent.

One may also allow h to grow: choose p between C_r and 2C_r by Bertrand, J=1 and Q=p-1, B=2h(p-1)^2+1. Then log p=Theta(h log h), log n=Theta(h^2 log h), and log m=h log p. Thus along this explicit sequence the selected families have m=n^(1/2-o(1)) directions and matching length p=n^o(1), for arbitrary phases. This gives a near-linear interval-width bound for these structured families only.

## 4. Modular transfer and obstruction to global application

The exact empty-gap lemma in FiniteModulus.md transfers the matching statement to every cyclic modulus M>max(n,n(n-1)), because a deficient union has at most n-1 sites and a gap longer than n; cutting at that gap lifts the same p-term rows. More generally the expansion bound (2) transfers for an integer expansion constant b>=1 at M>max(n,n floor((n-1)/b)) whenever the right hand side implies m<=b|A|. Distinct residues and row lengths are then preserved by the lift.

The digit method requires both small carry probability and a bounded projective-direction multiplicity. Arbitrary unrestricted direction sets do not satisfy these hypotheses in a common radix. No partition or dilation covering all directions at a small enough total matching cost is established. In particular the root n^(1+o(1)) and the modular growing-length expansion remain open. The proof does not rely on or change the existing written all-divisors endpoint.
