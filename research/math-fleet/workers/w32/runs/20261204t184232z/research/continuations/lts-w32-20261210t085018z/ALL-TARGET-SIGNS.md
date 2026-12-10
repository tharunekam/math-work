# Fully erased split-prime blocks with nonzero opposite residues

Research-only positive structural construction, not a solution of the root. Work in Gaussian integers. Let P_1,...,P_b be disjoint finite blocks of distinct rational split primes, all widths >=2. Designate P_1,...,P_(b-1) as targeted and P_b as a buffer. Choose a Gaussian prime pi_p of norm p for each p, put G=product pi_p, q=N(G), H=product conjugate(pi_p) over targeted p, Q=N(H), U=q/Q. The Gaussian ideals (conjugate(pi_p)) for targeted p are pairwise coprime and each is coprime to every chosen ideal (pi_s), including s=p.

For each slot s in block j choose c_s so that h_s=(G/pi_s)c_s has, modulo conjugate(pi_p) at each targeted p in block i, residue G times:
  +1 if i=j and p=s;
  -1 if i=j and p!=s;
  0 if i!=j.

This is possible by CRT since G and pi_s are units modulo every conjugate ideal. Choose a representative c_s in a fundamental square of H Z[i], with modulus <=sqrt(Q/2). If c_s vanishes modulo its own chosen pi_s, add H (nonzero modulo pi_s); this preserves all opposite residues and makes c_s nonzero modulo pi_s. Thus |c_s| <= (1+1/sqrt(2))*sqrt(Q). No coefficient-size assertion requires a full scalar CRT period.

For type word t selecting one slot per block put a_t=sum_j h_(t_j), and take A={a_t}, B=-A. At each chosen pi_p, all h_s for s!=p vanish and h_p does not. Therefore the omitted chosen-prime pattern recovers t. All a_t are nonzero, all distinct, and no a_t=-a_u: that equality forces t=u by omitted support, then 2a_t=0 impossible. The mixed vector a_t+a_u has chosen support exactly the union of their omissions, since coincident nonzero residues double in odd characteristic. In particular shared divisors are pair-dependent.

At every targeted opposite prime, each a_t has residue +G or -G, both nonzero. There is no common opposite target factor. For a targeted p, its rational norm label L=N(a_t+a_u) fails to be divisible by p iff both t and u omit p, because:
- neither omits p: chosen pi_p divides vector;
- exactly one omits p: opposite residues cancel;
- both omit p: chosen residues and opposite residues double, both nonzero.
Hence all omitted primes at differing endpoint types in each targeted block are erased, simultaneously on ALL mixed pairs. The exact target fingerprint is one of k_j+1 possibilities per targeted block (one per coincident type, or empty when distinct). All combinations are attained in the full mask. This is a count of actual attained fingerprints, NOT an upper bound on actual distances.

The maximum physical radius R satisfies
    R/q <= (1+1/sqrt(2)) * sum_j 1/sqrt(min P_j) / sqrt(U).
For any fixed targeted blocks, choose two or more arbitrarily large buffer primes to make this ratio as small as desired. The 549-declaration research receipt 48491029984 verifies unbounded weighted split-prime mass beyond every threshold (exists_split_prime_tail_weighted_mass_gt). Thus recursively choose separated targeted blocks, each with weighted mass >1 and width >=2, and a sufficiently large buffer block. This gives balanced disjoint exact coordinate sets with unbounded targeted sum log(p)/p, arbitrarily small R/q, and exact simultaneous erasure, without an opposite common target ideal. This proof does NOT guarantee gcd-one spectra for the asymptotic family at primes outside the targeted set. The finite examples separately verify gcd one. It does NOT prove little-o compression. In the additive full grid the number V of attained vector profiles is product binom(k_j+1,2), and the chosen-support property distinguishes the vectors. Norms can coincide across profiles but that is a separate requirement; the exact experiments show none.

Experiment all-target-signs.js selects CRT coefficients by Gaussian nearest-remainder reduction and a small surrounding square, then chooses a primitive candidate with lowest radius among 80 deterministic pseudorandom proposals. The four cases use separated blocks starting at 5, 101, 1009 and a buffer at 1009 or 10009. The smallest representative bound is not asserted for the randomized candidates (they use a larger constant); exact radii are checked. Full ordered mixed distances, prime coverage, primitive gcd and actual fingerprints are verified by replay-all-target-signs.js. The 500-point case has 33750 distinct labels, 33750 vector profiles, 216 target fingerprints and 1,200,000 successful omitted-prime erasures. Every pin is injective. Thus the fully erased fingerprints, even when simultaneously present everywhere and with extremely small physical radius relative to CRT period, fail to achieve scalar palette compression in these examples. No asymptotic improvement or upstream root filing. Same-worker separate implementation, not external review.
