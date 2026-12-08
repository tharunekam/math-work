# Cyclic order compression and saturated-direction Hall matching

2026-12-08. Elementary written proof, with exact finite JavaScript audit. No Lean or catalog verdict and no historical novelty claim. This concerns a restricted part of the modular child, not unrestricted growing-length arithmetic Kakeya.

## 1. The compression theorem

Let M be a positive integer and write G=Z/MZ. For each divisor t of M, let H_t be its unique subgroup of order t. For an arbitrary subset A of G there exists a subset B of the same cardinality such that, simultaneously for every divisor t,

    |B intersect H_t| >= max_{a in G} |A intersect (a+H_t)|.      (1)

Proof: factor M as the product of its coprime prime powers p_i^e_i and identify G with their product by CRT. In each coordinate of size p^e order its residues so the subgroup of order p^a is the initial segment of size p^a for every a=0,...,e; this is possible because these subgroups form a chain. In a coordinate fibre, replace the set of occupied coordinate values by the initial segment of the same size. This preserves cardinality. For a product coset C, hold the other coordinates fixed and replace the coset factor in this coordinate by the initial segment of its size. Before compression the intersection in a fibre is at most the minimum of the fibre size and coset-factor size. After compression it equals that minimum. Summing over the unchanged other coordinate factors shows that the intersection cannot decrease. Iterate through all coordinates, tracking the aligned version of each original coset. By CRT every coset of H_t is a product of coordinate cosets of the respective prime-power subgroups, and its final aligned version is H_t. The same compression of A is used for every coset, proving (1). The modulus 1 case is immediate.

## 2. Exact divisor-lattice relaxation

Let T be any set of divisors of M and let 0<=c_t<=t be integers for t in T. Minimize |A| subject to there existing at least one coset of H_t containing c_t points of A, for each t. The optimum equals the following integer program with tau(M) variables:

    minimize sum_{u|M} x_u
    0 <= x_u <= phi(u), x_u integral,
    sum_{u|t} x_u >= c_t for every t in T.                      (2)

Indeed (1) permits replacing all the chosen cosets by the aligned subgroups. The exact-order classes C_u={x in G: ord(x)=u} are disjoint, have sizes phi(u) (including phi(1)=1), and H_t is their union over u|t. Taking x_u=|B intersect C_u| proves one inequality. Conversely choose any x_u elements in each C_u from an integer feasible solution, and all the aligned cosets satisfy the constraints. Thus (2) is exact for the relaxed coset occupancy problem.

A useful lower certificate, for any nonnegative real weights lambda_t on T, is

    |A| >= sum_t lambda_t c_t
          - sum_{u|M} phi(u) max(0, sum_{t in T: u|t} lambda_t - 1).   (3)

This follows by multiplying the constraints by lambda_t, summing, and using x_u<=phi(u) for the positive excess of each coefficient. The weights need not be integral. The relaxation ignores the order of visits within a coset; it is NOT asserted to be exact for truncated arithmetic progressions.

## 3. Application to arbitrary-phase cyclic progressions

Suppose a set D of distinct residue directions has one k-term cyclic progression of each d contained in A, with k>=1. Let t(d)=M/gcd(M,d) be the additive order, T the represented orders, and m_t the number of directions of order t. Each progression occupies exactly min(k,t) distinct residues in one coset of H_t, so use c_t=min(k,t) in (2). Since m_t<=phi(t), (1) gives the explicit bound

    |D| <= |A| + sum_{t in T} min(m_t, max(0,t-k)).              (4)

For each order t, at most t-c_t of the elements of H_t are missing from B. Hence among the actual directions of that order, at most min(m_t,t-c_t) are missing. Sum over the disjoint order classes to prove (4).

For any J subset T we also have

    |A| >= |union_{t in J} H_t| - sum_{t in J} max(0,t-k).       (5)

Indeed every missing site in the union is missing in at least one of those H_t. In particular choose the divisibility-maximal orders in T: they cover the same union as all represented orders but need fewer deficit charges.

If k>=max T, every row is a full coset. Equation (1) proves the sharp extremal identity

    min_{independent phases} |union_{d in D} (a_d+H_{t(d)})|
        = |union_{t in T} H_t| >= |D|.                           (6)

The lower bound follows by compressing the union; equality is attained when all starts are zero. Apply the inequality to every subfamily and finite Hall gives distinct representatives of all the full cosets. This works for every cyclic modulus, no restriction on phases, no coprimality of directions, and includes zero if wanted. In the exact modular child, M>n ensures distinct directions automatically.

A weaker but convenient truncated-order bound is: if all orders satisfy t<=B_0 k for B_0>=1, then

    |D| <= |A| sum_{t in T} phi(t)/min(k,t)
         <= B_0 tau(M) |A|.                                    (7)

For each order, the selected coset contains c_t points, hence m_t<=phi(t)<=|A| phi(t)/c_t. Sum. A sharper near-saturation bound follows from (4): if all t<=k+h then |D|<=|A|+h tau(M), and when some t>k the union has size at least k. Thus b=1+ceil(h tau(M)/k) suffices (and b=1 in the fully saturated case). These are unconditional expansion estimates for restricted order ranges. For M polynomially bounded in n, the standard divisor bound tau(M)=n^{o(1)} gives subpower loss when B_0=n^{o(1)}. They do not give an exponent improvement for unrestricted directions: a prime modulus has almost all directions of order M, and the modular budget only permits small k.

## 4. Verification and scope

The companion checker enumerates one coset or absence for each subgroup order for all M<=20. This suffices for checking the sharp union inequality with all possible selected orders (additional cosets of a represented order can only increase a union). It separately enumerates every support A for M<=15 and checks cardinality-preserving CRT compression, (1), the order-cell deficit, maximal-order deficit, and density estimate across all lengths. It checks actual random cyclic AP families at twelve composite moduli through 210, and a constructed failure of unqualified SDR for five singleton rows. All arithmetic is exact, using BigInt bitsets. The archived receipt records two identical executions of the immutable checker. These tests do not establish Lean verification and no upstream PR is eligible on their basis.

The new relaxation may help rule out finite obstructions at highly composite test moduli, especially when many directions are saturated. For unrestricted large-order prime or rough directions it loses the progression structure, and does not settle any additional original integer-power case or the prize.
