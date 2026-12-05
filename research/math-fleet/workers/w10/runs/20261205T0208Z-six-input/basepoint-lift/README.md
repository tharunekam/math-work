# Integer slopes from a rational basepoint

Let a nonsingular rational Weierstrass curve have three rational finite two-torsion abscissae e₁,e₂,e₃. Completing the square gives a monic cubic F(X)=∏(X−eᵢ). Take a rational point with nonbranch abscissa O>max(eᵢ). Its ordinate after completing the square is a nonzero rational y₀. Set dᵢ=O−eᵢ and let L be their least positive common rational multiple, explicitly lcm(numerators)/gcd(denominators) in lowest terms. Then aᵢ=L/dᵢ are distinct positive integers with gcd one. All choices of scale yielding three integer positive slopes are positive integer multiples of this primitive L.

Exactly those positive integers x with a rational point above X=O+Lx satisfy the target square condition: the product ∏(1+aᵢx)=F(O+Lx)/F(O) is the square of the ratio of ordinates. A rational number whose square is integral is itself integral. Thus one congruence class of source-point abscissae gives the entire primitive target. Signed choices of ordinates have the same abscissa, and positive slopes in the increasing monic chart require the displayed outside-root basepoint. A permissible change of pole under a rational two-torsion translation has abscissa eᵢ+(eᵢ−eⱼ)(eᵢ−eₖ)/(X−eᵢ). The separate torsion-closure diagnostics use these additional rational coordinates. This basepoint formula specializes the earlier all-rational-origins normalization. The new evidence comes from complete S-integral lists, direct congruence filtering and the conductor consequence below.

If O and the eᵢ belong to Z[S⁻¹], then L and every O+Lx belong there as well. For an integral Weierstrass equation the ordinate of a rational point with S-integral abscissa is integral outside S too, by its monic quadratic equation. Thus a complete S-integral source list gives all positive integer inputs on *each* normalized model at those basepoints, at unbounded x. In the tables used here 2 belongs to S. The rational roots of the original two-torsion polynomial 4X³+b₂X²+2b₄X+b₆ have denominator dividing 4. In particular all are S-integral and occur in the signed lists. In the integer-abscissa Cremona file, at least two roots must be integral when the cubic splits. Indeed a rational point on an integral Weierstrass curve has square abscissa denominator, so a noninteger root has denominator four. The scaled cubic gives 4eᵢ integral, with second elementary symmetric sum of 4eᵢ equal to 8b₄. Two or three odd roots would contradict that parity. The third rational root is recovered from the trace. The Cremona completeness qualification below still applies.

## Data and calculation

Rafael von Känel and Benjamin Matschke's Table 1 under “S-integral points on elliptic curves of given conductor” states that both lists contain all S-integral points on all rational elliptic curves in the respective Cremona conductor ranges. These are all Q-isomorphism classes in the range, so a quadratic twist is included when its own conductor lies in the range. The assertion does not concern twists with conductor outside it. We rely on the authors’ enumerations and their stated use of Cremona's Mordell–Weil bases and elliptic logarithm sieve. This replay checks the equation, source hashes, unique labels, conductor range and denominator support. It does not recompute a Mordell–Weil basis or the source logarithm sieve. The high-rank Mestre example with a separately stated hypothesis is outside Table 1.

| Source | Curves | Listed rows | Split curves | Listed outer origins | Maximum positive target inputs |
|---|---:|---:|---:|---:|---:|
| von Känel–Matschke, N≤1,000, first 20 primes | 5,113 | 45,456 signed | 429 | 1,051 | 2 |
| von Känel–Matschke, N≤100, first 10,000 primes | 306 | 1,724 signed | 42 | 10 | 1 |
| Cremona integral abscissae, 490,000≤N≤499,999 | 58,044 | 92,322 abscissae | 1,595 | 1,264 | 2 |

The first table includes the target (1,2,5) with inputs 1,24 on 240c2 at O=6. The last bin includes (1,21,148) with inputs 6,4488 on 493395c2 at O=273. Rational two-torsion closure before considering basepoints and marks adds 674 and 1,985 coordinates to the first and third input pools respectively and leaves these maxima unchanged. Completeness for all unbounded integer inputs is asserted for the two small-conductor tables at the *listed* S-integral origins. The bigger torsion-closure test is a finite point-pool test. John Cremona's data page describes the integral lists as hoped to be complete after independent Magma comparisons. We use the high-conductor bin as an empirical result on the listed inputs.

Primary sources: https://bmatschke.github.io/solving-classical-diophantine-equations/ , https://arxiv.org/abs/1605.06079 and https://johncremona.github.io/ecdata/ . In provenance.json each of the three data files has an immutable full-commit raw URL, byte count and SHA-256. These were checked against the authors’ served files. Results in this packet are arithmetic summaries; it contains no redistribution of the complete external lists.

## Necessary collision outside S

For a primitive triple a,b,c, take the integral monic model

    Y²=(X+ab)(X+ac)(X+bc),     P₀=(0,abc).

The original input x maps to X=abc·x. After any rational Weierstrass isomorphism to the selected global minimal representative, the minimal abscissa O of P₀ is still above the three finite roots because the change in abscissa has positive slope. The primitive basepoint normalization recovers exactly a,b,c. Indeed lcm(ab,ac,bc)=abc when gcd(a,b,c)=1, and scale and origin commute with the abscissa change.

Suppose the associated curve has conductor N≤1,000 and six positive integer inputs. By the first complete S-integral table, O must have a denominator divisible by a prime p outside the first 20 primes, hence p>71. At such an odd prime write the local minimalization as X=u²Xmin+r with n=vₚ(u)≥0 and r p-integral. This is the usual integral-to-minimal Weierstrass change: at p≥5 one may pass to short equations using p-integral shifts and then scale down by a power of p. The selected global minimal representative differs from a local minimal equation by a p-adic unit scaling and an integral abscissa shift. If vₚ(r)≥2n, including r=0, then O=−r/u² is p-integral. This also disposes of n=0. Nonintegrality therefore gives n≥1 and vₚ(r)<2n.

On a minimal integral model every finite rational two-torsion abscissa is p-integral for odd p, by its cubic with unit leading coefficient. Consequently

    ab ≡ ac ≡ bc ≡ −r  (mod p^(2n)).

All three pair products have valuation vₚ(r)<2n. Equating their valuations forces vₚ(a)=vₚ(b)=vₚ(c), and primitivity then forces this common valuation to vanish. Division by units in the congruences yields a≡b≡c modulo p^(2n). In particular p² divides gcd(a−b,a−c). For N≤100 the second table yields the same statement with p>104729. These conclusions are conditional on the cited S-integral table completeness. They impose no restriction on curves above these conductors.

## Exact controls and constructive direction

The code recovers the five published inputs on (1,8,28440881) from the monic model at O=0. A local construction demonstrates the collision arithmetic without imposing a conductor bound. Put p=73, h=p², a=1,b=1+h,c=1+2h. In the model X=hXmin−1 the roots are −1,−2,−(3+2h), pairwise distinct modulo 73, so this curve has good reduction at 73. The basepoint is O=1/73² and the primitive normalization gives the three indicated slopes. This is an example of the local necessity, with no six-mark assertion.

For a constructive next search on a small-conductor source, take a point O=m/q² with a prime p>71 dividing q on a curve having integral roots eᵢ. Then K=lcm(|m−q²eᵢ|), L=K/q². The primitive slopes K/(m−q²eᵢ) are automatically equal modulo the p-part of q², since all denominators are congruent to the unit m. Candidate target inputs are exactly the source points with X=(m+Kx)/q². This suggests selecting low-conductor rational points with a prescribed new denominator prime, then collecting source points in this specific numerator progression, or projecting the resulting triple through the generalABC Pell equations. The S-integral tables already settle the origins whose denominators use only the stated S.

## Reproduction

Fetch the three exact URLs in provenance.json under the file names bounded100.tmp, bounded-input.tmp and intpts490.tmp, checking the listed SHA-256. The commands below regenerate the receipts.

```sh
python -B provenance.py > provenance.json
python -B search.py bounded100.tmp S > bounded100.json
python -B search.py bounded-input.tmp S > bounded1000.json
python -B search.py intpts490.tmp I > cremona490.json
```
