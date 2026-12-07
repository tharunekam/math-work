# Three 47-smooth inputs on the coefficient pair (1,2)

For every integer c>2, call a positive integer x supported if 1+x and 1+2x both have all their prime factors at most 47. Exactly **19** coefficients give three distinct supported inputs at which (1+x)(1+2x)(1+cx) is a square. There is no upper bound on c or on x.

| c | All supported inputs | Number of positive inputs at every height |
|---:|:---|---:|
| 23 | 1, 10, 840 | 3 |
| 53 | 1, 8, 12, 25, 840 | 5 |
| 145 | 24, 71, 840 | 3 |
| 149 | 1, 3, 73, 924 | 4 |
| 187 | 2, 24, 92 | 4 |
| 211 | 4, 5, 104, 840 | 4 |
| 287 | 24, 142, 840 | 3 |
| 1129 | 3, 31, 563 | 3 |
| 1887 | 22, 840, 942 | 3 |
| 3061 | 80, 84, 1529 | 3 |
| 4187 | 13, 24, 2092 | 3 |
| 7957 | 24, 220, 3977 | 3 |
| 13301 | 19, 24, 6649 | 3 |
| 19229 | 37, 840, 9613 | 3 |
| 28901 | 9, 84, 14449 | 3 |
| 73187 | 42, 127, 850, 36592 | 4 |
| 348727 | 24, 188, 174362 | 3 |
| 542089 | 3, 80, 3363 | 4 |
| 1217711 | 4, 220, 1104 | 4 |

Consequently, any (1,2,c) having six distinct positive inputs must have **at least four distinct inputs** x with a prime at least 53 dividing (1+x)(1+2x).

## Exact projection

Rafael von Känel and Benjamin Matschke's complete table for the first fifteen primes supplies 839,638 coprime positive S-unit additions. Using 1+(2x+1)=2(x+1) gives exactly 757 positive supported heights. The source commit is 97034f286c52b8e64f82bf00816a561aa01e26cd and the normalized SHA-256 is recorded in the manifest. [Author source](https://github.com/bmatschke/solving-classical-diophantine-equations/blob/97034f286c52b8e64f82bf00816a561aa01e26cd/s-unit-equation/solutions_2_3_5_7_11_13_17_19_23_29_31_37_41_43_47.txt)

For each height h let d_h be the squarefree kernel of (1+h)(1+2h). A coefficient occurs iff 1+ch=d_h y² with y integral. The increasing-subset sieve visits 2,736,568 prefixes and discards 2,704,992 at a modular test. There are 23,787 complete triples on the frontier. Additional simultaneous tests modulo a single integer exclude 966. Seventy triples contain a split pair of quadratic fields and are settled by ordinary divisor enumeration. Another 3,577 triples reuse the earlier 4,254 completed norm systems. Write g for the gcd of each triple of heights. The normalized heights h/g use C=gc as coefficient. The last projection tests g|C and all original equations before recording c.

There are 19,174 new nonsplit systems. The existing two-field exponent bound and the original norm-orbit implementation close 19,143 of them, with 152,371 representatives and 25,414,140 exponent-residue tests. The ordinary data file is the byte-identical intermediate recording of these 19,143 fields. The 31 null entries index the separate certificates proved below and are all necessary in the final coverage check. The ordinary field vectors give first pair, prime cap, stage cap, allocation cap, final stage, residue-test count, representative count and the complete normalized coefficient list. All 19,143 vectors were replayed with the unmodified prior solver. [Earlier four-input proof](UnanchoredFour.md)

## A modular proof for generalized Pell equations with a long period

For a selected pair a<b of normalized heights the positive variables satisfy H²−dV²=k², where H=2abC+a+b, k=b−a and d is the squarefree kernel of ab d_a d_b. This follows by factoring H²−k²=4ab(1+aC)(1+bC). Each simultaneous solution produces a positive pair H,V. The squarefree d is larger than 1.

Set g₀=gcd(H,V), m=(k/g₀)². Indeed g₀² divides k². A common prime factor of V/g₀ and k/g₀ would also divide H/g₀. Thus V/g₀ is invertible modulo m. Let z be the representative in [0,m) with H/g₀≡z(V/g₀) mod m, using z=0 when m=1. Then z²≡d mod m. The previous elementary congruence-line enumerator returns every candidate m,z. Write C₀=V/g₀ and H/g₀=m A+z C₀. Coprimality gives gcd(A,C₀)=1. Rationalizing yields

```math
\left|\frac A{C_0}-\frac{\sqrt d-z}{m}\right|
=\frac{1}{C_0^2(H/V+\sqrt d)}<\frac1{2C_0^2}.
```

By Legendre's criterion A/C₀ is a regular continued-fraction convergent. The verifier retains the V=0 case separately. Start the complete quotient (p+√d)/q at p=−z,q=m. Consuming a partial quotient u changes p to p′=u q−p and q to q′=(d−p′²)/q. After n quotients let (A,C₀) be the first column of the convergent matrix. Substitution of the fractional linear transformation in mX²+2zX+(z²−d)/m gives the transformed polynomial (−1)^n times q_n X²−2p_n X+(p_n²−d)/q_n. Comparing leading coefficients gives

```math
(mA+z C_0)^2-dC_0^2=(-1)^n m q_n.
```

Therefore the positive-norm event is exactly q_n=(−1)^n. The initial partial quotient can be negative. The signed integer division in the verifier also handles negative rational denominators. It tests all transient events, including q_n=−1.

With s=floor(√d), a reduced complete quotient exceeds 1 and has conjugate strictly between −1 and 0. From a reduced state every successor is reduced, with q positive, and q=1 forces p=s. The principal cycle beginning at (s,1) is periodic. The reduced-state map is invertible since the negative conjugate of the next quotient determines the preceding digit. Thus a reduced state capable of reaching (s,1) already lies on this cycle. Place a checkpoint every 1,024 steps beginning at (s,1). The circular gap from the last checkpoint back to the start is at most 1,024. A reduced line failing to reach any checkpoint within this spacing can never have a later positive-norm event.

At a matching checkpoint, multiply by the remaining interval product to reach (s,1). There is no q=1 state strictly between another checkpoint and the terminal state. A terminal event at odd n is discarded for an even cycle. For an odd cycle one period corrects the parity if needed, and every second period preserves it. All 31 periods used in this certificate are even. This accounts for every positive-norm event before or after the checkpoint.

A digit u contributes the matrix [[u,1],[1,0]], of determinant −1. For a checkpoint with prefix matrix U and whole cycle T, the remaining interval is U⁻¹T. All matrix products may be taken modulo the product of the odd primes through 251. For each matched line the first row of the terminal matrix weighted by g₀(m,z) gives the needed H residues after multiplying by successive copies of the parity-preserving cycle matrix. For each small prime enumerate the coefficient residues meeting all three square conditions. This computes permitted H residues, including at primes dividing 2ab or a square multiplier. Enumerate the matrix order to the identity and intersect all permitted exponent classes by exact least-common-multiple lifting. Each isolated early event is checked directly.

The longest case has heights 221944,336179,20384687 and multipliers 361868177,657107,2044926619. On the first pair the discriminant 38144482455206572286 has a 25,302,710-step principal cycle. All 27 congruence lines are excluded by primes 3,19,47,7 at final exponent modulus 3. Across the 31 systems the computations give 1,497 congruence lines, 671 principal orbit seeds and 2,472 exponent-residue tests. The light integer recurrence uses q_next=q_previous+u(p−p′). The direct check recomputes every q_next=(d−p′²)/q in BigInt arithmetic. These two recurrences reproduced all the certificates, and the earlier balanced-orbit implementation independently excluded 28 of the 31 systems.

## Final check

Exactly 22,708 frontier triples have no positive coefficient. After lifting the gcd and removing duplicate coefficients c=1,2, the remaining triples give the 19 rows printed above. The 19 complete fixed-fiber calculations independently give twelve models with three positive inputs, six with four, and the known five-input model (1,2,53). Those counts include all inputs of any prime support. [Full fixed fibers](../luca-najman-neighbors/regular-63-and-three-inputs.json)

Use `node verify-unanchored-three.mjs --all` for the complete verification including inherited fields. The `--fields FIRST LAST` switch verifies a range, `--compressed` checks all 31 long cycles by direct integer division, and `--projection` rebuilds the finite frontier and all 19 full fixed fibers. [Machine-readable manifest](unanchored-three.json)
