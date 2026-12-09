# Cylinder entropy and adversarial phase corruption in dense prime bands

Written research result, 2026-12-09. Not a Lean or stock verdict. This extends PartialDirectionCertificates.md to joint (not necessarily independent) phase laws and adaptive Hamming corruption. It is not a worst-case bound for the entire prime pool.

## 1. Exact finite inequality

Let P>=2 be an integer and let N distinct primes p in (P,2P] be available. Fix an interval I of W<=P^2 consecutive integers. A random vector Z specifies one residue Z_p modulo each p. Assume the cylinder bound

    Pr(Z_p=c_p for all p in J) <= u^|J|                    (1)

for every nonempty subset J and every choice of residues, with 0<u<=1 (a larger u is also harmless). No independence is needed. An adversary, after seeing Z, may alter at most E of its coordinates and choose one arbitrary k-term progression per prime within I, all of its sites in the resulting prime residue. If some row cannot be placed, restrict the assertion to those rows that can be placed. The following bounds the probability of ANY Hall-deficient such placement.

For k>=6 put g0=k(k-1)+2. More generally one may use any established integer lower bound g0 on the number of rows in a deficient subfamily. Assume 4E<=g0. If g0>N, failure is impossible. Otherwise write h0=ceil(g0/4) and t_h=min(W,floor(48h/k)). Then

    Pr(failure) <= sum_{h=h0}^N binom(W,t_h) (u binom(t_h,2))^h/h!.     (2)

All constants are explicit. The exact bound also applies to the event that Z lies within Hamming distance E of any phase vector admitting a deficient placement.

Proof: any two distinct prime rows have at most one shared site, since their shared-site spacing is >=pq>P^2>W-1. For a deficient g-row family with union size s<g, site multiplicities m_x satisfy sum m_x=kg, sum m_x(m_x-1)<=g(g-1), and sum m_x^2 >= (kg)^2/s > k^2 g. Consequently g-1>k^2-k and g>=g0.

Sample each site of the deficient union with probability 6/k. If T is the sample and B counts rows with fewer than two hits, then E[k|T|+24B] < 12g. Indeed k E|T|=6s<6g and each bad-row probability is (1-6/k)^k+6(1-6/k)^(k-1) <= 7 exp(-5)<1/4 (k=6 is immediate). Thus a deterministic T has |T|<12g/k and B<g/2. More than g/2 rows have two hits; at most E of those phases were altered. At least g/4 unaltered prime labels therefore have two hits at their ORIGINAL residue. Let h be their number; h>=h0, g<=4h and |T|<=floor(48h/k). Pad T inside I to exactly t_h sites.

For fixed T let C_p count residues modulo p with at least two sites in T. Each such residue requires a pair of distinct sites, and each pair witnesses at most one prime in (P,2P], because its nonzero difference has absolute value <P^2. Hence sum_p C_p <= binom(t_h,2). For fixed h, the union bound over h-subsets J and compatible residue tuples, followed by (1), gives

    Pr(at least h original phases hit twice in T)
      <= u^h sum_{|J|=h} product_{p in J} C_p
      <= u^h (sum_p C_p)^h/h!.

There are binom(W,t_h) supports, which proves (2). This argument explicitly permits the corrupted coordinates and all row placements to depend on the complete phase vector. It does not count the choices of corrupted phases.

## 2. Quantitative consequence

Suppose u<=D P^(-lambda), for fixed D>=1 and 0<lambda<1. If

    k >= max(6,48 log W),
    k^2 >= 4608 e^2 D N/P^lambda,

then (2) is at most (4/3)4^(-h0). In fact binom(W,t_h)<=W^t_h<=exp(h) and h!>=(h/e)^h. Since t_h<=48h/k, each summand is <=(1152 e^2 D h/(k^2 P^lambda))^h<=4^(-h). Empty or impossible cases contribute zero.

Taking W=2Pk (integer slots), the elementary upper prime count N=O(P/log P) gives, for sufficiently large P, a sufficient k of order

    P^((1-lambda)/2)/sqrt(log P).

It tends to infinity faster than log W and W<=P^2 for fixed lambda>0. Thus the width is O(P^((3-lambda)/2)/sqrt(log P)), with failure exp(-Omega(k^2)), even against E<=floor((k(k-1)+2)/4) adversarial coordinate changes. For lambda>1/3 this is a polynomial improvement over exponent 4/3, for this phase-law hypothesis only. For every fixed eta>(1-lambda)/2 with eta<1, k=ceil(P^eta) gives each summand <= P^(-c h) for a positive c and sufficiently large P (using N<=2P). Consequently failure is exp(-Omega(k^2 log P)) whenever nontrivial.

The written CoprimePeriodSets.md estimate (immutable f0e0b7f845c8ac9f6a5477f10f12046a908910ab) implies the stronger g0>=c k^3 with an absolute c>0 for sufficiently large k, since any deficient prime subfamily of g rows obeys k^3<=C g. Substituting that lower bound in the SAME exact proof gives corruption radius Omega(k^3) and replaces the exponents k^2 in the probability statements by k^3. This refinement is conditional on that written estimate, not an independent Lean result. If g0>N no failure is possible.

## 3. Full entropy endpoint and global prime family

For lambda=1, take W=2Pk and fixed k>=96. Let f=48/k<=1/2. Since h<=N<=P for integer P, f h<=W. The function t log(eW/t) increases for t<=W, so

    binom(W,t_h) <= (eW/(fh))^(fh).

Each summand in (2) is then bounded by

    [B (h/P)^(1-f)]^h,
    B=(1152 e D/k^2)(2e k/f)^f.

Choose k sufficiently large that B<=1/4. For h<=sqrt(P) the bracket is <=(1/4)P^(-1/4); for h>sqrt(P) it is <=1/4. The summed failure is <=(4/3)[4^(-h0)P^(-h0/4)+4^(-floor(sqrt(P)))], hence O(P^(-A)) for any prescribed A by taking k sufficiently large. A fixed bounded number of adversarial coordinate changes can also be accommodated by making k large enough that 4E<=g0.

For all primes <=n, use disjoint windows for dyadic bands P>=sqrt(n)/2 (and one separate window of O(n) slots for the smaller primes by greedy matching). Translating the local coordinate shifts preserves (1). No independence across bands is needed. If (1) holds within each large band with u<=D/P, allocate W=2Pk per band and sum the failures with exponent A' >2A+2. This yields width O_{D,A,E}(n) outside probability O(n^(-A)), simultaneously arbitrary placements in those windows and up to E adversarial prime-phase changes. More generally for fixed 0<lambda<1 the large-band widths sum geometrically to O_{D,lambda}(n^((3-lambda)/2)/sqrt(log n)); the large-band failure sums are superpolynomially small. Here k is chosen separately by band and the admissible corruption budget is its local floor(g0/4).

## 4. Deterministic phase-list consequence and scope

In any product of arbitrarily prescribed residue lists of cardinality at least P^lambda per prime, uniform independent selection has u<=P^(-lambda). When (2)<1 there is a tuple in that product whose ENTIRE radius-E Hamming neighborhood has matching for every admissible placement in I. Thus the bad phase set cannot contain such a product, even after E-neighborhood enlargement. The lists need not be intervals, and can be completely irregular. The tuple is existential, not every point in the product.

This is a nonuniform/dependent-law extension of the site-compression method. It does not imply that arbitrary fixed prime phases satisfy (1), or that the unrestricted prize conjecture is solved. For the original true-multiple random-offset setting the preceding typical-shift theorems already give stronger all-divisor estimates; the new result concerns resilience, arbitrary phase lists and joint laws. No historical priority is asserted.
