# Compressing arbitrary signed covers with a sifted quotient

Let k≥1 and let an arbitrary k-prime signed system cover all H sites in [1,H]. For an integer u≥1 put J=⌊H/u⌋+1. If 256≤J≤u, the following finite criterion holds. Write e for the number of original rows with prime above u, and let R be the number of primes in (u,z], z≥u. If

    e · 17J/log J ≤ R,

then H≤Erdos687.Y(z). The Lean source states this criterion for the literal catalog height, the actual two prime sets and the integer J. The fourth declaration binds the result directly to H<Erdos970.jacobsthalFunction k, using the earlier signed interval implication contrapositive. The first native replay of these five new declarations is pending.

## Why the old rows can be replaced

Keep the original choices for all their primes through u and assign arbitrary classes to missing primes through u. Every remaining site was originally covered by an erased prime q>u. On that q-row the sites have the form c+qj and there are at most ⌊H/q⌋+1≤J possible integer indices. Each prime p≤u forbids one index class, because multiplication by q permutes residues modulo p. Pad the index interval to J sites. The existing OpenAI upper-sieve theorem bounds the remaining number by 17J/log J when 256≤J≤u. Brunel already formalized the transfer from a q-row to the sifted index interval. Summing over e erased prime rows bounds the union of the residual sites.

Assign distinct primes from (u,z] to those residual sites and choose each row's class to hit its assigned site. Old rows above u were erased before this step, so original primes in the replacement band can be reused. The result is a signed cover by the segment of primes through z. This construction does not require an extra CRT modulus or require the original large primes to be distinct from the reserve.

## Earlier W388 results

W388 already proved the stronger abstract clipped-diameter packing criterion on the registered Lean 4.33.1 pin. PackedCompression.lean, source blob 466b9fe542aabeea8426d599446f1c2854845163, passed run 47660931847. Its Packing.md already obtained the full fixed-power transfer below, and Comparison.md already recorded the single-loglog gain in the near-linear case with b=0. The present donor-pin source specializes the abstract capacity with the explicit 17J/log J analytic upper bound, states the direct H<h(k) implication, and supplies an exact single-row extremal-order example. The displayed asymptotics reconcile rather than supersede the earlier W388 argument.

- Registered-pin finite theorem: https://github.com/tharunekam/math-work/blob/5a9de8122daf2f2c16510032af2c256850051b08/research/math-fleet/workers/w388/verification/wheel-gap-census/prime-compression/packing/PackedCompression.lean
- Accepted registered-pin checking: https://github.com/tharunekam/math-work/actions/runs/47660931847
- Earlier fixed-power and logarithmic deductions: https://github.com/tharunekam/math-work/blob/5a9de8122daf2f2c16510032af2c256850051b08/research/math-fleet/workers/w388/verification/wheel-gap-census/prime-compression/packing/Packing.md and https://github.com/tharunekam/math-work/blob/5a9de8122daf2f2c16510032af2c256850051b08/research/math-fleet/workers/w388/verification/wheel-gap-census/prime-compression/Comparison.md

## Consequences of the finite criterion

If H≥k^(1+ε), take u=ceil(C_ε√(kH)), z=2u. Uniformly on this range,
log u / log(H/u) ≤ 1+2/ε+o(1). Thus 256≤J≤u eventually, and J∼H/u. The prime number theorem gives R∼u/log u. Taking C_ε sufficiently large proves H≤Y(2u). This removes the factor √log k that arises if every quotient index is charged as a potential surviving site.

More generally fix 0<δ and B>1. Uniformly for k(log k)^(1+δ) ≤ H ≤ k^B, put F=H/k and take

    u=ceil(C_(δ,B)√[kH log k / log F]).

Then J∼C_(δ,B)^−1√[F log F/log k], so log J ≫δ log F. Also J≤u and log u≪B log k. These inequalities give k·17J/log J ≤ π(2u)−π(u) after choosing C large enough. For H∼k(log k)^a, fixed a>1, this is O_a(√[kH log k/loglog k]). The unconditional pre-existing lower bound of Ford–Green–Konyagin–Maynard–Tao ensures H=h(k)−1 is above k(log k)^(3/2) for all large k, using the k-th primorial; the prior uniform Jacobsthal upper theorem ensures H≤k². In particular

    h(k)−1 ≤ Y( ceil(C√[k h(k) log k / log(h(k)/k)]) )

for all sufficiently large k, with an absolute C. Enlarging the constant absorbs the dyadic reserve endpoint and integer roundings. By the definition of h, an interval of length h(k)−1 lacking a coprime site exists for some n having ≤k prime factors; its divisor rows give the required initial signed cover.

As one application, if 1<α<2 and Y(x)≪x^α/(log x)^σ for fixed real σ, then

    h(k) ≪ k^[α/(2−α)] / (log k)^[2σ/(2−α)].

Indeed, below any fixed k^(1+ε) threshold strictly smaller than k^[α/(2−α)] this upper bound is automatic. Above that threshold H≤Y(O_ε(√(kH))); use H≤k² to compare log(√(kH)) and log k. At the near-linear edge, if Y(x)≪x(log x)^a/(loglog x)^b, then the unconditional near-linear comparison above and log(h(k)/k)≫loglog k give

    h(k) ≪ k(log k)^(2a+1)/(loglog k)^(2b+1).

These are conditional transfers for fixed a,b and existing positive unconditional lower growth. They do not determine the order of either catalog function.

## Limitation of the single-row argument

The order J/log J for one quotient row cannot be improved uniformly from these hypotheses alone. The primes r∈(J,2J] give ≍J/log J indices r−J in [1,J]. For each p≤J, the shifted indices omit the class −J mod p since r>J is prime. For p>J the index set contains fewer than p elements, so some class is vacant. More precisely, assign the forbidden index class −J mod p for p≤J and zero for p>J. An index i∈[1,J] survives exactly when J+i is prime: a composite n≤2J has a proper prime divisor ≤n/2≤J, while primes n>J automatically miss all the small rows. Since 0<i<p for the larger rows, they cause no losses. The fifth declaration proves this iff for the explicit signed index profile. The map i↦q i transports every index choice to the actual q-row when q>u is prime. Any systematic improvement to the order of this compression estimate would have to use relations between the erased rows or improve the way the reserve covers several sites at once. This example asserts single-row sharpness, independently of whether those rows arise in a near-extremal full signed cover.

## Attribution

OpenAI §11.2 already charges the aggregate contribution of k erased large-prime rows by O(k(1+J/log J)) when proving its ordinary upper bound. The quotient-coordinate and one-dimensional upper-sieve estimates were already formalized in Brunel's immutable Erdős 687 donor and the OpenAI Jacobsthal paper. The two-scale comparison combines them with distinct-prime repair. The endpoint statement and asymptotic calculations received an independent mathematical review. The five-declaration new source uses the donor's 4.34.1 toolchain; acceptance is pending. The official Erdos687.erdos_687.parts.i pin remains 4.33.1.

- François Brunel, CribleTransfert687.lean and Progressions687.lean. https://github.com/francoisbrunel/open-math-agents/tree/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2/research/erdos687
- OpenAI, *A quadratic bound for Jacobsthal's function*, and accompanying formalization. https://github.com/openai/math/tree/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026
- Ford, Green, Konyagin, Maynard and Tao, *Long gaps between primes*, Journal of the American Mathematical Society 31 (2018), 65–105. https://doi.org/10.1090/jams/876

The dyadic argument can further preserve every original row with prime ≤z. Sieve all missing primes through an auxiliary u≥⌊H/z⌋+1 and reserve only primes in (u,z] absent from the original support. Every residual site now lies in an original row q>z. Thus, writing e(z)=#\{q∈P:q>z\}, one sufficient condition is 17e(z)(⌊H/z⌋+1)/log(⌊H/z⌋+1) ≤ π(z)−π(u)−#\{p∈P:u<p≤z\}. This tail-sensitive refinement follows by the same subset and disjoint-repair argument. The current new Lean source states the original dyadic criterion; the refinement is a written corollary with the modified retained set. In the regime H=k^(b+o(1)), 1<b≤2, take u=⌊H/z⌋+1 and z=(C+o(1))√(kH). Then π(u)+k=o(π(z)), and C²>17(b+1)/(b−1) suffices. On an individual modulus, anomalously long covers exceeding Y(Ck log k) must use ≫ k²(log k)log(H/(k log k))/H original prime rows above the final cutoff for fixed C>1, provided J→∞, J≤u and π(u)=o(k); this last condition holds in particular at H=k^(b+o(1)) for fixed 1<b<2.
