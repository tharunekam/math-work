# Limited independence and short CRT seeds for robust prime matching

2026-12-09. Written elementary proof, not Lean/stock acceptance. This extends CylinderEntropyCorruption.md from unrestricted-order cylinder control to a fixed, much smaller number of coordinates. No unrestricted worst-case exponent or historical priority claim.

## 1. A deterministic certificate with a prescribed number of covered rows

Let g rows each have k>=2 distinct sites, with a union of s<=2g sites. Fix an integer 1<=h<=g/2 and put
    t=max(2,ceil(32 sqrt(g h)/k)).
There is a subset T of at most t sites meeting at least h rows in at least two distinct sites.

Proof: draw t sites independently with replacement from the union. Split the draws into parts of lengths floor(t/2) and ceil(t/2). For one row, require a hit in the first part, then a hit on a DIFFERENT site of that row in the second part. Conditional on any successful first part, the second part has probability at least 1-(1-(k-1)/s)^ceil(t/2). For z in [0,1] and positive integer a, (1-z)^a<=1/(1+az), by Bernoulli applied to (1-z)^(-a) (z=1 separately). Since floor(t/2)>=t/3, ceil(t/2)>=t/2 and k-1>=k/2, the probability of two distinct hits is at least
    [ (kt/(4s))/(1+kt/(4s)) ]^2.
Write x=sqrt(h/g)<=1/sqrt(2)<3/4. By s<=2g and the chosen t, kt/(4s)>=4x, so the displayed probability is >=[4x/(1+4x)]^2>=x^2=h/g. Linearity of expectation guarantees a draw sequence meeting at least h rows twice. Its distinct sites form T. This proof needs neither independence between row-hit events nor enumeration of placements.

The ceiling can be implemented exactly as the least t>=2 with k^2 t^2>=1024 g h.

## 2. Finite limited-cylinder theorem, allowing adaptive corruption

Let S consist of N distinct primes p in (P,2P], and consider a common integer window of W<=P^2 consecutive sites. For an integer 6<=k and 1<=H<=N assume the original phase vector Z satisfies
    Pr(Z_p=c_p for all p in J)<=u^|J|
for every |J|<=H and residue tuple c. No hypothesis on larger cylinders is made. An adversary may change at most E<=floor(g0/4) phases, where g0=k(k-1)+2, and then choose arbitrary rows of k distinct sites in the window compatible with the changed phases. There is at most one row per prime. Rows need not be consecutive progressions. The following bounds the probability of ANY Hall violation, simultaneously over all such adversaries:
    h0=min(H,floor(g0/4)),
    t_h=min(W,max(2,ceil(56h/k)))                 (h<H),
    t_H=min(W,max(2,ceil(32 sqrt(NH)/k))),
    Pr(failure) <= sum_{h=h0}^H binom(W,t_h) (u binom(t_h,2))^h / h!.   (1)

If no k-site row fits, the event of a violating family of such rows is empty. If g0>N, the event is also empty.

Proof: if g rows violate Hall, their union has size s<g. Two different primes cannot divide a positive difference <P^2, so each unordered pair of sites belongs to at most one row. Thus g k(k-1)<=s(s-1)<g^2 and in fact g>=g0, since s<=g-1 and (g-1)(g-2)<g(g-1). Delete the at most E corrupted rows, leaving g'>=3g/4 unmodified rows whose union has size <=s<2g'. Put h=min(H,floor(g'/2)); then h>=h0. Apply section 1 to the unmodified rows. If h<H, g'<=2h+1<=3h, hence 32 sqrt(g'h)<=56h. If h=H, g'<=N. Pad the resulting certificate to t_h sites inside the window.

For a fixed padded support T, let C_p(T) count the residue classes modulo p carrying at least two sites of T. Select one unordered witness pair for every such (p,class); the pairs are distinct since a difference <P^2 has at most one prime divisor >P. Therefore sum_p C_p(T)<=binom(t_h,2). For any h distinct prime labels with specified compatible phases the assumed cylinder bound applies, since h<=H. Summing over the labels and their compatible phases gives at most u^h times the h-th elementary symmetric sum in the C_p, bounded by (u sum C_p)^h/h!. Now sum over all padded supports and h. The event uses only ORIGINAL unmodified coordinates; the adversary's dependence on all phases costs no factor. This proves (1). The same proof with E=0 is valid.

Any stronger deterministic lower bound g>=G0 on Hall witnesses, if independently available for the specified row type, may replace g0 throughout. No stronger bound is required here.

## 3. Polynomially shorter independence and seed length

Fix 0<eta<1/2 and D>0. Let S be the full dyadic prime pool, N~P/log P, k=ceil(P^eta), W=2Pk, and choose
    C_eta=(256/eta)^2,
    H=ceil(C_eta N/k^2).
For sufficiently large P, H<=N, H tends to infinity, W<=P^2 and H=O_eta(P^(1-2eta)/log P). Assume the cylinder bound only up to H, with u<=D/P. Then (1) is at most
    2 P^(-eta min(H,floor(g0/4))) = exp(-Omega_eta(min(k^2,H) log P)).   (2)
Here the threshold for P can also depend on D. The result survives E=floor(g0/4) adaptive phase changes (if E>N the impossible-witness case is already trivial).

Indeed t_H/H<=32/sqrt(C_eta)+2/H<=eta/4 eventually. For h<H, t_h/h<=56/k+2/h<=eta/4 eventually, uniformly for h>=h0 because h0 tends to infinity. For both types t_h^2/h=O_eta(N/k^2+1/h), using h<=N, so e u binom(t_h,2)/h=O_{eta,D}(k^-2) (use k^2<P). By h!>= (h/e)^h and binom(W,t_h)<=W^t_h<=P^(eta h/2), each summand is <=P^(-eta h) eventually. The geometric sum gives (2). For eta>1/4 the required H is o(k^2), so the independence order is smaller even than the elementary minimum Hall witness size.

A concrete distribution with this cylinder bound is obtained as follows. By Bertrand choose a prime Q with 2P<Q<4P (or <=4P at the small boundary). Choose uniformly H independent coefficients in F_Q, form a polynomial of degree <H, and at each p in S evaluate at p mod Q. Evaluation at any h<=H distinct field points is uniform on F_Q^h (the h by h initial Vandermonde submatrix is invertible). Map each evaluated value in [0,Q) to its residue modulo p. Any individual residue has probability at most ceil(Q/p)/Q<=1/p+1/Q<=2/P. The joint cylinder bound thus holds with D=2. CRT gives a corresponding global offset class modulo the product of these primes (negate phases if using positions relative to the offset). This uses Q^H possible seeds, log_2(Q^H)=O_eta(P^(1-2eta)), rather than the Theta(P) bits needed for uniform prime phases. For actual random offsets from these seeds, (2) ensures matching in W slots; for every prime the window contains at least k sites with its residue. This is also uniform over all choices of k-site compatible rows. These seeds are NOT guaranteed to cover all CRT offsets, and selecting a good seed is not a proof of worst-case matching.

The construction extends to all prime directions <=n at width O_eta(n^(1+eta)). Allocate disjoint windows by dyadic bands P>=sqrt(n)/2, each of width 2P ceil(P^eta), and one greedy window of O(n) slots for smaller primes. Use a single field Q>2n with Q<=4n and polynomial degree less than the maximum of the needed H over the active bands (and at least 1). The same Vandermonde argument gives the cylinder bound separately in each band, even after the deterministic phase translation to its allocated window. The needed maximum is O_eta(n^(1-2eta)/log n), by the dyadic prime estimate and geometric growth; the total seed entropy remains O_eta(n^(1-2eta)). Each active band has failure at most exp(-n^c) for some c=c(eta)>0, from (2), so union bounding O(log n) bands gives failure exp(-n^{c'}) for a positive c' depending only on eta. No cross-band independence is required. One can also allow the stated corruption budget separately per band; the small-prime greedy window works for arbitrary phases. Width is a geometric sum. This is a result for prime directions, not all composite periods.

## Status and scope

The prescribed-size certificate and limited-cylinder argument are elementary and independent of earlier Fourier, sieve, or midpoint results. Asymptotic prime counting uses the classical dyadic prime number estimate, and the construction uses Bertrand and elementary interpolation. The native audit tests exact finite sampling, rational lower bounds, pair capacity and finite-field cylinder counts, not the asymptotic estimates or any Lean theorem. The unrestricted arbitrary fixed phases, all-composite matching and modular child remain open. The main written all-divisors exponent 4/3 is unchanged.
