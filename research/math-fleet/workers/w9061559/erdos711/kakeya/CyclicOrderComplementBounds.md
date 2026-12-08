# Complement bounds for nearly complete cyclic rows

2026-12-08. Companion to CyclicOrderCompression.md. Written proof and exact finite audit only.

## 1. Exact near-saturation and nonzero Hall matching

For represented orders t<=k+1, the divisor-lattice program in CyclicOrderCompression.md is exact even for actual k-term cyclic progressions, not just arbitrary coset occupancies. If t<=k, the required coset is full. If t=k+1, any k of its sites omit exactly one site and therefore constitute k consecutive visits in ANY generator direction of that coset: begin one step after the omitted site. Thus every feasible integer solution of the occupancy program supplies actual rows for all directions of the represented orders.

Moreover for nonzero distinct directions with t(d)<=k+1, every independently phased k-term cyclic family has an SDR. For any nonempty subfamily, the union U of its aligned subgroups contains all its directions and zero, so |U|>=|D|+1. The maximal-order deficit bound loses at most one site: only the single order k+1 can be unsaturated. Hence the actual union has size at least |D|. Apply Hall. This handles a genuinely truncated case, with no assumption on the modulus or coprimality.

## 2. Two missing sites force few generators

Let C be a coset of H_t, where t>=2, and let k<t. If two distinct sites u,v in C are outside A, then there are at most 2(t-k-1) residue directions of additive order t whose k-term progressions in C can be contained in A.

Translate C and identify H_t with Z/tZ. Any such direction is now a unit d modulo t. Its k visited sites form a consecutive block in the cyclic order given by d. The complement consists of h=t-k consecutive visits in the same direction. Since u and v both belong to it, v-u=j*d modulo t for an integer j with 1<=|j|<=h-1. Let g=gcd(v-u,t), which is positive and less than t. Because d is a unit, gcd(j,t)=g. In particular g divides j. There are at most 2 floor((h-1)/g) nonzero such j, and each congruence j*d=v-u modulo t has at most g solutions (even if nonunits are allowed). Their product is at most 2(h-1). This argument keeps composite moduli; it does not require cancellation of j.

Consequently if no H_t coset has all but at most one site in A, the number m_t of represented directions of order t is at most

    m_t <= 2(t-k-1) floor(|A|/k)

for k<t, since every eligible coset contains at least k distinct sites and the cosets of H_t are disjoint.

## 3. Full-order matching and a mixed-order sufficient threshold

For M>=2, any family of distinct full-order directions modulo M with arbitrary phases admits an SDR when

    k >= min(phi(M), ceil((2M-2)/3)).                            (1)

The phi(M) bound is immediate from the row sizes (or full saturation when k>=M). For the other bound, in a Hall subfamily of full-order rows, let A be its union. If |A|>=M-1 then |D|<=phi(M)<=M-1. Otherwise choose two missing sites in the whole circle and apply section 2 with t=M. This gives |D|<=2(M-k-1)<=k<=|A| whenever the rows are unsaturated. The saturated case is already covered.

For arbitrary distinct nonzero directions of mixed order modulo M, a sufficient common length is

    k >= max(1, ceil(M-1-phi(M)/3)).                            (2)

Indeed every proper order divides M and is at most M/2, so a subfamily with only proper orders is saturated at this threshold (M=2 is direct). If full-order directions occur and |A|>=M-1, Hall holds. Otherwise |A|>=k, and by section 2 there are at most 2(M-k-1) full-order directions. There are at most M-1-phi(M) nonzero proper-order directions. Thus |D|<=3M-3-phi(M)-2k<=k<=|A|. Again k>=M is trivial.

For prime M, (2) reduces to ceil((2M-2)/3). None of these bounds reaches the growing-length budget when large orders are unrestricted. They are finite structural statements about near-saturation, not an improvement of the global polynomial exponent.

The exact audit verifies the missing-pair bound across all support subsets for small moduli, each represented coset and each k, with actual cyclic progression membership rather than just occupancy. It also checks the mixed-order and full-order thresholds and the near-saturation Hall inequality. No Lean or stock verdict.
