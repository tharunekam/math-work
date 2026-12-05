# All fixed shifts apart from four possible odd parts

For the same normalized inverse-ground family as TAME-DESCENT.md, fix k≥1 and write k=2^s b with b odd. If

    b ∉ {3,9,15,21},

then in every sufficiently large half-degree m the differential uniformity is at least six. The dimension cutoff is the explicit k-dependent one in TAME-DESCENT.md. The same holds for the reciprocal normalized power. Thus among k≤K at most 4(1+floor(log₂ K)) shifts can escape this eventual conclusion; the density of covered fixed shifts is one. The original half-degree condition still gives further exclusions for those four odd parts. In particular every k not divisible by 24 was already settled for all sufficiently large m.

More precisely put a=2^{v₂(m)} and assume a|k. For a=8 the remaining possible ratios l=k/a are 3,6,9,12,15,21, and for a≥16 they are 3,6,9,15,21. Here and below that wording records what this sieve leaves; it does not assert any four-uniform example for an exceptional ratio. For a≤4 every fixed shift was covered in TAME-DESCENT.md.

## A small shift at an auxiliary prime

It suffices to treat 3|l and a≥8. Choose an odd prime q₀ not dividing 2l(2^a+1), and put r equal to the least absolute residue of l modulo q₀. Suppose 3 does not divide r. Apply the all-sextic descent from TAME-DESCENT.md to the auxiliary ground shift ar. It supplies a component over GF(2^a) for a specific trace-one C. Therefore the degree-q₀ test field will contain a separated triple as soon as the auxiliary Hasse–Weil bound is positive. The target shift al has the same test cover, up to the fixed-C inverse equivalence, since l≡±r mod q₀. Its period divides 2l(2^a+1). The coprime auxiliary prime now descends a component for the target itself.

For D=2^(ar)≥256, the cover degree d satisfies d<3D² and the genus bound g₃<3d³. Indeed g₂<2dD+d², which gives g₃<2d³+3d²D<3d³. If S=2^(a q₀/2)≥7d³ then S²+1−2g₃S−2d³>0. Since 7d³<189D⁶, the following integer tests suffice:

* for a=8, q₀≥12r+3;
* for a≥16, q₀≥12r+1.

For a=8 the first inequality supplies a factor 2^12 beyond D⁶. For a≥16 the second supplies a factor at least 2⁸. This test is uniform in the dyadic base degree.

## A prime for every ratio beyond 20,000

For x≥20,000 there is a prime q₀≡3 mod 4 in (x,17x/16]. For 20,000≤x≤8·10⁹ put y=17x/16≤10¹⁰. Ramaré–Rumely's Table 2 for modulus four gives |θ(t;4,3)−t/2|≤1.780719√t for both endpoints. The difference is at least x/32−1.781(1+√(17/16))√x>0. For x≥8·10⁹ Bennett–Martin–O'Bryant–Rechnitzer give |θ(t;4,3)−t/2|<t/(160 log t). The difference remains positive since the two errors total less than (33/16)x/(160 log x)<x/32. References are [Ramaré and Rumely, Table 2](https://ramare-olivier.github.io/Maths/rumely.pdf) and [Bennett et al., Theorem 1.1](https://arxiv.org/abs/1802.00085).

Take x=l. This prime cannot divide 2^a+1: such a divisor would give two multiplicative order 2a, divisible by four, while q₀−1≡2 mod 4. It exceeds l and the reduced r=q₀−l lies between one and l/16. As 3|l, the prime q₀≠3 gives 3∤r. Finally q₀≥17r≥12r+3.

## Exact small interval

For 3≤l<20,000, multiples of three only, nearby-primes.mjs sieves the primes, certifies the actual multiplicative order of two modulo q₀ and tests the nearest r for both signs. For a=8 it conservatively allows primes whose order is not a power of two at least 16. For a≥16 the excluded powers of two begin at 32. A prime passing this test cannot divide 2^a+1 in the stated range: as a is a power of two, divisibility forces the order to equal 2a. Each accepted row also checks q₀≥12r+3 or 12r+1 respectively and 3∤r. The complete two residual lists above are reproduced by running the script. The remaining odd parts are exactly the four candidates in the statement.

This is a uniform reduction of a two-parameter family to four possible odd parts. It uses written curve and number-theoretic arguments and exact integer computation.
