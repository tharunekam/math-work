# Prime-square omission fingerprints for variable Gaussian orientations (research only)

## Repair of the single-omission assertion

The assertion that a fully included rational prime p and a point with one Gaussian factor over p always give distance norm of exact p-adic valuation one is false: for p=5, a=(-15,-15), b=(-19,-18), N(b)=685, while N(a-b)=25. The committed experiment also gives examples for p=13,17,29. The issue is cancellation when the two Gaussian valuations at one split factor are equal. This is an exact counterexample to the unrestricted local assertion, not a reconstruction of the uncommitted generation-65 source.

Replace the full factor p by p^2. Use one Gaussian prime pi or conjugate(pi), of norm p, at an omitted slot. Choose k disjoint finite blocks P_j of rational split primes, m_j=|P_j|, each p>=17, and one integer t_j with 1<=t_j<=m_j. Define Q=product_{p in all blocks} p^2. A word picks a t_j-element omission subset S_j in every block, and independently chooses one of the two orientations at each omitted p. Its point is

    z = product_{p not omitted} p^2 * product_{p omitted} pi_or_conjugate(pi).
    N(z) = Q^2 / product_{p omitted} p^3.

Choose pi with odd real part and even imaginary part. All words have odd real and even imaginary coordinates; their i-multiples have opposite parities. Gaussian unique factorization proves injectivity of the word map. A and B are arbitrary masks from the words and i times the words, respectively, so they are disjoint. All points are nonzero. Orientations may differ across slots, words and colors; no single relative rotation between fixed divisor templates is needed.

At every nonomitted slot p of pin a, both coordinates of a are multiples of p^2, so

    N(a-b) = N(b) mod p^2.

Consequently p^2 divides the actual squared distance iff b does not omit p. At exactly one omitted slot p, the norm is congruent to N(the omitted point) modulo p^2, so the valuation is exactly one. At neither omitted slot both points are multiples of p^2, hence the valuation is at least four. At both omitted slots with opposite Gaussian orientations, reduction modulo the two prime ideals shows neither divides a-b, so p does not divide N(a-b); with same orientation, at least that prime ideal divides a-b. Thus each pair misses at most t_j split primes in block j, all of which lie in both omission subsets. This is actual distance divisibility, not a bound on the number of distance labels.

## Actual palette lower bound

Fix a nonzero pin a with omission sets T_j. For an opposite point b of support S=(S_j), the integer squared distance determines the projected support

    J_a(S) = (S_j minus T_j)_j

by testing p^2 divisibility for all p outside T_j. Labels arising from different projections cannot coincide. Within one fixed full support S all opposite points lie on the circle of squared radius Q^2/product_{p in S} p^3. A circle of distance centered at a nonzero pin meets this origin-centered circle in at most two points: subtract the circle equations to obtain a nontrivial affine line, then intersect with the circle. Equivalently, a fixed norm and fixed dot product with a determine the signed perpendicular coordinate up to sign. This is independent of orientation, physical diameter, and the number of blocks.

Write b_S for the actual number of opposite points with support S. Then for every nonzero pin,

    K >= sum_{J} ceil( max_{S:J_a(S)=J} b_S / 2 ),

with the sum over nonempty projection classes. Proof: for each J take an occupied support attaining the finite maximum; at least ceil(b_S/2) different actual labels occur, and projections have disjoint label sets. This is a lower bound on the entire mixed palette via a single pin.

In particular, if t_j=1 for every block, then J_a(S) uniquely determines S: in any block a nonempty projected support is the omitted prime itself, and an empty projected support forces S_j=T_j. Therefore K>=ceil(|B|/2) for every pin, every pair of arbitrary masks and all orientations. This repairs the earlier candidate by changing the prime-power construction, not by assuming an invalid valuation. A balanced little-o solution is impossible in this subfamily.

For general t_j, the disjoint-support subfamily also has injective projection. Thus K>= (1/2) times the number of b with S_j disjoint from T_j in every block. If A has uniform support distribution (e.g. full word set), a uniform pin avoids each fixed b support with probability

    rho = product_j binom(m_j-t_j,t_j) / binom(m_j,t_j),

interpreting a binomial as zero if necessary. Averaging gives some pin with at least rho*|B| opposite points of disjoint support, hence K>=rho*|B|/2 even when B is arbitrary. If m_j>=3t_j-1 and sum_j t_j^2/(m_j-t_j+1)<=C, the ratio is >=exp(-2C), using log(1-x)>=-2x for 0<=x<=1/2 on the product of factors 1-t_j/(m_j-i), i=0,...,t_j-1. This excludes the asymptotic saving for these uniformly distributed sparse multi-omission families.

If B contains all words, b_S=2^{sum t_j}. The number of projections is product_j sum_{h=0}^{min(t_j,m_j-t_j)} binom(m_j-t_j,h): every outside subset of size h has an extension by t_j-h elements of T_j. The above bound becomes half the orientation multiplicity times this number, valid for every pin. This bound may deteriorate for dense omission supports; no assertion of general linear growth is made there.

## Actual growing-weighted-mass construction

For t_j=1, choose successively widely separated blocks of split primes each having sum log(p)/p>=1. Existence follows from divergence of reciprocals of primes 1 mod 4 (Dirichlet; same cited source as generation 64), and log(p)/p<1/2 for p>=17. Use all words in both colors, n=product_j (2m_j). Every mixed pair covers weighted mass at least k/2, since at most one prime per block can fail. Each allocated prime is omitted in both colors with opposite Gaussian orientations in some mixed pair, so no allocated prime divides the gcd g of the entire squared palette. Common scaling by 1/sqrt(g) makes the integer squared spectrum primitive, preserves its cardinality and preserves all allocated p divisibilities.

Raw physical radius is <= Q / (product_j min P_j)^{3/2}. Here Q is the full prime-square CRT period, NOT the squarefree period. The ratio tends to zero; we do not claim the same bound relative to the squarefree period. Common normalization only reduces height. This produces genuine balanced masks with variable orientations, growing weighted mass, primitive actual spectra and vanishing height/prime-square-period, but their palette is at least n/2. This is not a positive solution of the root.

## Review and verification

The modular identity is ordinary integer congruence, not a probabilistic assumption. Both omitted orientations use exact Gaussian prime valuations (all other rational primes are coprime); when opposite, in each prime ideal one point is a unit and the other is zero. When exactly one omits p, reducing modulo p^2 avoids the earlier equal-valuation cancellation. The norm formula uses p^4 for a full p^2 factor, p for an omitted factor. Origin-circle intersections require a nonzero pin, which holds. Projection counting never substitutes necessary support counts for actual palette counts: it selects disjoint families of realized labels and applies the circle-fiber bound to each.

The committed BigInt experiment verifies every mixed pair and its divisibility and projection properties, independently reconstructs coordinates by integer polynomial expansion, and checks dot-product distances. The separate replay reconstructs from the prime-square period divided by the omitted p^2 factors, then independently computes all distance histograms via the norm and dot identity. The replay is same-worker independent implementation, not independent human review or Lean kernel verification. The finite blocks and capped masks are experimental choices; they do not assert growing weighted mass in the finite samples, nor unrestricted optimality. The asymptotic mass claim above follows separately from prime reciprocal divergence.

No official root checker was run or claimed accepted. The previous 486-declaration baseline is authoritative. As of this run corrected checker 47938362703 has no jobs or artifacts; superseded 47905007106 still has queued job 146927168993. Successful runs 47454568642, 47457039329, 47706828475 each retain nonexpired artifact and successful job. Standalone Lean interfaces below are research-only and uncompiled. No local Lean or independent human review was available; no site lease or filing was obtained. The site pending endpoint could not be read. The missing CLAIM.json at its requested path returned 404; ownership is determined by the live operations and legacy registries.
