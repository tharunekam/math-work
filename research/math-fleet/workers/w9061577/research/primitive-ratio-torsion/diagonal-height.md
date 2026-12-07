# A uniform height bound for any rational 2-torsion exception

Let H=max(u,v) for positive, odd, coprime u,v. If the Jacobian of the 8782 ratio cubic has a nonzero rational 2-torsion point, then

    H > 2^(10^127).

This statement concerns all such ratios, including those with no integral or rational point on the associated plane cubic. The corresponding integral ratio case is excluded at every height by the simpler argument in diagonal-obstruction.md. The arithmetic used here allows the named point of the diagonal elliptic curve to have unknown index in the full rational group.

## The diagonal elliptic curve

The two preceding notes show that A=u³+v³=Dk³, B=u+v=D h³ or 9D h³, D=299856261311, and h even. The rational point Q on the rank-one torsion-free curve

    E: y²+y=x³−(27D²+1)/4

has x=3Dk/B, reduces to the identity at good 2, and satisfies

    q=x³/(27D²),    w³+(1−3w)q−Dq²=0

for some rational w. At every good p≥5 with p∤D, a point reducing to an affine point has p-integral x and q. The monic equation then forces w to be p-integral. Thus the reduction of Q lies either at the identity or among the affine points for which the displayed cubic in w has a root modulo p. In particular the identity survives every local test. The rank computation, the seed G=(285979449,4773017430913), and the necessary condition at 2 appear in diagonal.gp and the preceding note.

## Finite coefficient sieve

Write E(Q)=Z·R₀, G=iR₀, Q=aR₀. If l divides the index i and p is a good reduction prime, then [#E(Fp)/l]G=O whenever l divides #E(Fp). A failure of this equality gives a certificate l∤i. For a modulus L with gcd(i,L)=1 use n=a/i modulo L. At any good p with #E(Fp)|L one has Q mod p = nG mod p. The computations use the completed-square chart y'²=x³−27D²/4. For p≡2 (mod 3), cubing permutes Fp, so #E(Fp)=p+1. At the other good primes the script counts all points. It enumerates every allowable q by solving the quadratic in q for each w, tests the complete cyclic orbit of G, and retains the identity.

Start with L=4324320 and 3|a from good 2. Fourteen local tests in the receipt cut the 1441440 candidates down to a single class, n=0. Thus L divides a. To lift a known divisor M of a, take one prime l at a time and form L=lM. The only candidate classes modulo L are n=jM for 0≤j<l. Intersect these classes with all local conditions at the recorded good primes of group order dividing L. When only zero survives, lM divides a. Lifts with distinct l obtained from the same M can be multiplied before the next round. Each prime divisor of the final M has an explicit finite certificate that it does not divide i. No assumption that G is primitive is needed.

At the prime ceiling 30000 and auxiliary-prime ceiling 199, four simultaneous lifting rounds force

    M = 4365200109234919271271467416044234808722402203009279325122316140526909477306912000

to divide a. Hence Q=M R for a nonidentity rational point R. The sieve also exhibits 1773 separate good primes with #E(Fp)|M. For each, Q reduces to O, so p|B and p³|B by the earlier valuation lemma. The product 8D∏p³ divided by two gives a 20585-digit lower bound for H directly.

## Explicit height amplification

For an affine nonidentity point S on E write x(S)=a/b in lowest terms with b>0. Real points satisfy x³≥27D²/4, so a>b>0. Set d=27D². In the completed-square chart the duplication formula is

    x(2S) = F/G,    F=a(a³+2db³),    G=b(4a³−db³).

Nonidentity rational points have infinite order, hence G≠0 at all their iterated doubles. Write h(S)=log a. We claim gcd(F,G)≤C=3⁶D². If a prime divides b, it does not divide F. At 2, if a is odd then F is odd, whereas if a is even then G is odd. For an odd prime dividing a, divisibility of G requires p|d. If p|D then v_p(d)=2 and 3v_p(a)≥3 gives v_p(G)=2. If p=3 and v₃(a)≥2 then v₃(G)=3. For p=3 and v₃(a)=1 the identity 4(F/a)−G/b=9db³ bounds the smaller of v₃(F/a),v₃(G) by five, hence the smaller of v₃(F),v₃(G) by six. For an odd prime dividing neither a nor b, the same identity forces p|9d whenever both F and G vanish modulo p. But then F is a unit. This accounts for every possible common prime.

At the real place F≥a⁴ and max(F,|G|)≤(1+2d)a⁴. Thus
4h(S)−log C≤h(2S)≤4h(S)+log(1+2d). Summing the geometrically decreasing errors gives

    h(S)−log(C)/3 ≤ hcan(S) ≤ h(S)+log(1+2d)/3,

where hcan(S)=lim 4^(−n) h(2^n S) is twice the usual Néron–Tate height. In particular hcan(jS)=j² hcan(S). See Silverman, *The Arithmetic of Elliptic Curves*, Chapter VIII §9, for this quadraticity. The constants in the comparison are derived above.

The J=10^18+1 positive multiples jR for 1≤j≤J have distinct x-coordinates. Indeed equal abscissas would give jR=±j'R, and R has infinite order. There are at most 10^18 positive reduced fractions a/b with b≤a≤10^9. At least one jR therefore has h(jR)>log 10^9. Since 8C<10^27, its canonical height exceeds log 2. Consequently hcan(R)>(log 2)/J². On the other hand k≤H and B≤2H, so the reduced numerator of x(Q)=3Dk/B is at most 3DH. It follows that

    log₂ H > M²/J² − log₂(3D) − log₂(1+2d)/3 > 10^127.

The final comparisons are checked as integer inequalities. This gives an unconditional explicit range after the certified rank-one computation. It leaves open the existence of rational 2-torsion beyond this range on slopes that already fail integral local solubility.

## Reproduction

Run `gp -q diagonal.gp` for the rank data, then `node diagonal-sieve.mjs > replay.json` and `cmp replay.json diagonal-sieve.json`. The site-independent finite script uses no dependencies or randomness. Its JSON records every active prime, every surviving count, the index witnesses, all forced primes and the exact bound. For background on heights and good reduction see [Silverman, Chapters VII and VIII](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf).

An independent Python verifier uses polynomial Frobenius and Euclidean gcd for each finite cubic. Run `python3 check-diagonal-sieve.py diagonal-sieve.json`; it checks the published certificate without importing the producer.
