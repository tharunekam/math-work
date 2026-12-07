# Denominator primes and the smallest cube strip

The fixed columns of roots are (2,9,33) and (15,16,34). An additional positive rational column is written (x/q,y/q,z/q) with a common reduced positive denominator. Put D=721, E=35929 and F=35208. The three integer differences of cubes are Dq³, Eq³ and Fq³. The results here concern this fixed strip.

## Inputs from the descent

In Z[ω], where ω²+ω+1=0, the simultaneous descent leaves three candidate cube classes. In each row, the three forms y−ωx, z−ωx, and z−ωy are respectively κ₁,κ₂,κ₃ times cubes. Multiplication by g has already been included in κ₃.

| Cover | g | κ₁ | κ₂ | κ₃ |
| --- | ---: | --- | --- | --- |
| First | 3 | 9−2ω | 33−2ω | 33−9ω |
| Second | 2 | 16−15ω | 34−15ω | 34−16ω |
| Infinity | 1 | 1−ω | 1−ω | 1−ω |

The four-pattern obstruction is an additional input. For a new column, four different split prime divisors of q must witness, respectively, precisely XY equal, precisely XZ equal, precisely YZ equal, and all three residues different. Equality refers to numerator roots modulo that prime. The two finite covers have q coprime to 6. The infinity cover has 6|q. The computation first uses these conditions, then reports the subset satisfying the sharper conditions at 3 below.

## Cubic character at an arbitrary split denominator prime

Write p=1 mod 3, e=vₚ(q)>0, and choose t of order three in Fₚ. All three roots are units at p. Write their residues as x(1,r,s) with r,s in {1,t,t²}. For each pair take (R,S,G,κ) from (1,r,D,κ₁), (1,s,E,κ₂), (r,s,F,κ₃). Use both embeddings ω↦α with α=t or t², lifting α to its p-adic root. Denote by χ(a)=a^((p−1)/3) the cubic character of a nonzero residue.

* If S−αR is nonzero, the linear factor V−αU has valuation zero and leading-unit character χ(x)χ(S−αR).
* If S=αR, its valuation is 3e+vₚ(G). Its leading-unit character is χ(x)χ(G₀/(3α²R²)), with G₀=G/p^vₚ(G). In fact (V−αU)(V²+αUV+α²U²)=Gq³. The second factor reduces to 3α²R²x², and χ(x⁻²)=χ(x).

For each component the valuation difference between the factor and κ must be nonnegative and divisible by three. The characters of their leading units must agree, with one common χ(x) across all six components. The test includes p=7,19,31,61,103,163, the split prime divisors of DEF. The code lifts α to precision p^(vₚ(Nκ)+1) to compute the leading unit of κ even when κ vanishes modulo p. At these split primes vₚ(κ) in each embedding is at most one, so all e≥1 give the same outcome.

These conditions characterize local solvability for the chosen signature and cube classes at p. Choose any rational p-adic unit x with the common character. The cube equations have Hensel lifts y,z in the prescribed unit residue classes since 3 is a unit. A quotient of linear forms by κ is a cube of a p-adic integer precisely when its valuation is a nonnegative multiple of three and its leading unit is a cube. Both components of the split Eisenstein algebra are checked.

For the infinity cover the all-equal signature always survives. Every other signature requires p=1 mod 9 and requires G to be a cube in Qₚ for each pair of unequal residues. To see the congruence on p, a nonvanishing component forces χ(x)=χ(R⁻¹) when S=R, or χ(x)=χ((αR)⁻¹) when S=α²R. Write (r,s)=(tⁱ,tʲ). The exponent sets of the required powers of χ(t) are {0,1} for (0,1),(1,0), {0,2} for (0,2),(2,0), {1,2} for (1,1),(2,2), and {0,1,2} for (1,2),(2,1). Thus χ(t)=1 and χ(x)=1. At a vanishing component use (1−α)²=−3α. Its condition is then vₚ(G)=0 mod 3 and χ(G₀)=1, as asserted.

## Precision at 3

Let λ=1−ω. For a λ-unit m+nω, the ω coefficient of its cube is 3mn(m−n), divisible by nine since 3 does not divide m+n. The real coefficient m³+n³−3mn² is ±1 mod 9, by the possible residues of m,n modulo three. Thus every λ-unit cube is ±1 modulo 9 in Z[ω].

On the infinity cover, q is already divisible by three and the roots are 3-adic units. Dividing y−ωx by 1−ω gives ((2y+x)+(y−x)ω)/3. Its image modulo λ is y, a unit. Its ω coefficient is therefore divisible by nine, yielding 27|y−x. Since v₃(y²+xy+x²)=1 and 3 does not divide D, v₃(y−x)=3v₃(q)−1. It follows that 9|q, and hence 18|q.

On each finite cover Dq³ is a unit at three. The first linear factor is a λ-unit and the preceding calculation gives (x,y)≡±(2,9) or ±(15,16) modulo nine, respectively. Lifting cubes from modulo nine to modulo 27 gives Dq³≡±D mod 27, so q≡±1 mod 9.

These restrictions at three are locally attainable for the specified class. A finite unit q≡±1 mod 9 is a rational 3-adic cube, so it scales the known column preserving its classes locally. On infinity, take x=1 for 9|q. The roots of y³=1+Dq³ and z³=1+Eq³ can be chosen congruent to 1 modulo 3⁵, and each normalized linear factor then lies in 1+9O. Every such unit in the completed Eisenstein ring is a cube: solving (1+3u)³=1+9a amounts to u+3u²+3u³=a, whose derivative is a unit.

## Distinct primes and exact positive-pair replay

Any product-minimizing choice of four distinct witnesses uses one of the first four eligible primes within each pattern. Otherwise one of four smaller primes remains available after the other three choices. Enumerating split primes through 28,627 supplies four witnesses for every cover and pattern. The minimizing products before multiplying any required factor of six or eighteen are 41,607,178,071,301; 6,748,412,971; and 735,459,733. These are necessary products. The additional local restrictions of other primes may further increase the denominator.

For raw cores r≤10¹² the upper bound on a slot's prime is the floor of 10¹² divided by the least product of three distinct primes occupying the other slots. The raw infinity search therefore extends to p=1,274,033. For denominators q≤10¹² on that cover, using 6r≤10¹² reduces the maximum to 212,338. Assignments with the same four-prime product are deduplicated before enumeration of q. The preserved search uses every multiple allowed by the conservative branch condition, including those excluded by later local conditions.

| Cover | Distinct raw cores r≤10¹² | Cores fitting the branch factor | Distinct q≤10¹² tested | q also satisfying the sharper condition at 3 |
| --- | ---: | ---: | ---: | ---: |
| First | 0 | 0 | 0 | 0 |
| Second | 487 | 487 | 719 | 241 |
| Infinity | 12,462 | 1,656 | 5,587 | 1,252 |

For each of these 6,306 denominators, every positive divisor h of Eq³ with h³<Eq³ was tested. A positive pair z=x+h is possible only if 4Eq³/h−h²=3(2x+h)². The modulus filters enumerate every possible residue x. The survivors use exact integer square roots, positivity and parity checks, followed by exact middle cube testing. The divisor height is computed by taking the integer cube root of Eq³−1. Every counted divisor is an exactly representable integer below 33·10¹²; cubic, square-root and middle-root arithmetic use BigInt.

Across 61,849,102 divisors the computation found 12,637 positive outer pairs. The two known full columns each appeared for every denominator. The only other outer pair after reducing the common denominator was (3123/37,3184/37), appearing 25 times. Its middle numerator cubed would equal 30,495,542,680, strictly between 3124³=30,488,290,624 and 3125³=30,517,578,125. The search therefore excludes a new full positive column with reduced denominator at most 10¹² on this strip under the stated inputs.

The separate one-billion replay counts all q≤10⁹ with at least four distinct split prime factors independently by inclusion–exclusion and by generating each q from its four smallest split prime factors. For a given h=z−x a prime p|q with p|h has vₚ(h)=3vₚ(q)+vₚ(E) except at three, where one is subtracted. Primes dividing q that are inert or equal to three must divide h. At least one split prime divides h and at least three fail to divide h. The remaining exponents of h divide the part of E away from q. This produces 68,767,115 differences and no positive pairs satisfying the necessary collision assignments. At eleven representative q, a second routine builds every divisor of Eq³ first and then imposes the valuation conditions.

## Reproduction

Run these commands from the directory containing the three CommonJS files. Each program uses integer arithmetic and the Node standard library. The saved JSON files contain the raw outputs of the ECMAScript verifier executions. The tab-separated list fixes the sorted candidate sets used for the trillion-denominator replay.

```sh
node check-billion.cjs
node check-split-classes.cjs
node check-trillion.cjs
node check-trillion.cjs --lists
```

## Independent fixed-q congruences

As a second check on the 10¹² result, `node check-fixed-q.cjs` uses only modular arithmetic on the viable denominator set after the sharper 3-adic filter. At p not dividing q, put (X,Y,Z)=(x,y,z)/q in Fₚ. Enumerate the normalized cube equations Y³−X³=D and Z³−X³=E. For each cover and pair, enumerate every image κ(a+bω)³ in Fₚ[ω]/(ω²+ω+1) by integer coefficient arithmetic. The three values q(Y−ωX), q(Z−ωX), q(Z−ωY) must simultaneously lie in their three respective images. For q divisible by p the program conservatively retains that candidate.

For fixed p the tests depend only on the class of q in Fₚ×/(Fₚ×)³. On the second cover the counts after p=19,37,73,109,127,379 are 72,21,9,2,1,0, starting from 241. On infinity, p=5,7,11 reduce 1,252 to 118,4,0. This route independently excludes every candidate before any square-root computation.
