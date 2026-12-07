# Exact three-level classification over every residue ring

Fix m≥2 and a residue λ. Let Ω(m,λ) in SL₂(ℤ/m)/{±I} comprise the classes with lower-left entry c in {0,λ,−λ}. A closed bilateral two-copy matching assigns to both copies of every point distinct targets from identity, left or right S, and left or right T or T⁻¹. The following list is necessary and sufficient, both at m and on the full inverse image of Ω in every signed group SL₂(ℤ/n) with m|n.

| Case | Exactly when a matching exists |
|---|---|
| gcd(λ,m)>1 | Always |
| λ a unit, m≥10 | λ² is different from both 1 and −1 modulo m |
| λ a unit, m=9 | λ is 2 or −2 modulo 9 |
| λ a unit, 2≤m≤8 | Never |

All positive cases give simultaneous assignments to every subset by restriction. For example m=65, λ=12 has λ²=14 and λ⁴=1. It does admit a matching. For m=25, λ=2 the region upstairs admits a matching although its complete reduction mod 5 fails. At m=9 the two unit pairs ±2 and ±4 behave differently.

## Uniform construction

If a prime p divides m and λ, every source has c=0 and d≠0 modulo p. Keep x and give it xS as a second target. Right multiplication is injective and the second images have lower-left entry d≠0 modulo p. This includes λ=0, even when m=2.

For a unit use the grid and the upper-triangular reservations of three-lower-left-levels.md. Those steps use only the inverses of λ and of the lower-right entry of an upper triangular matrix, which are units here. The grid c=λ still contains exactly m² sites. Its normalized coordinates α,β and determinant equation b/λ=αβ−t with t=λ⁻² hold without a field assumption. For m≥10, t avoids 0,±1 precisely in the positive unit cases. At m=10 there are no such units.

For m≥35 the central board again reduces to 33 integer boards, since [−17,17] has at most one representative of a residue, and every relevant difference αβ−h has magnitude at most 33. The finite board certificates from the prime proof therefore apply unchanged. For 11≤m≤34 the new check tests all 280 unit values t outside 0,±1 at their actual modulus. Every one of the 17,244 central requests has a distinct admissible target in its own board.

It remains to control a column α outside the nine central columns. The exceptional β in [−4,4] satisfy αβ=t+u for u in {0,1,−1} modulo m. Zero is never exceptional. Let g=gcd(α,m) and q=m/g. For g=1 there are at most three solutions among these nine rows. For g=2 and m≥35, t itself is a unit and only the two other right sides can be divisible by g. For each such right side there is at most one of the nine β since q≥18. For g≥3, at most one of the three right sides is divisible by g, since they occupy three consecutive residues modulo g. Its solutions form a single residue class modulo q. When q≥3 that gives at most three exceptional rows. The case q=1 would give α=0. If q=2 the residue class must be odd, so the only extra case has bad rows −3,−1,1,3. Its seven requested positions match into the nine positions by vertical T-steps and self. For the finite range 11≤m≤34 every actual ordinary column is also checked: 4,430 column instances, 41 distinct bad subsets, 12 instances of a four-row pattern. The unchanged 93 general small-pattern certificates and this additional pattern complete the proof for every m≥10.

As a direct check on the construction, the program rebuilds the physical matrix at every source and assigned target in all 532 positive unit regions from m=11 to 65. It checks every mark and collision, assigning 3,295,056 targets counted across those separate regions. The projective upper triangular count is mφ(m)/2 when m≥3. Together with the sheet's m² grid sites this checks the full region cardinality even at nonprime moduli.

## Necessity and the finite exceptions

At m≥7 the 20-element radius-three projective integral ball embeds and has at most 36 closed bilateral neighbors. When λ²=1 the central determinant-one scalar λI transports its lower-left entries 0,±1 into 0,±λ. When λ²=−1 use diag(λ,−λ); its conjugation preserves the allowed marks. Either transformation transports the deficient subset into Ω. This covers all unit obstructions at m≥10.

At m=2 the unit region is the whole group of six elements. At 3≤m≤9 the exhaustive physical matchings and explicit deficient subsets give the remaining table. The file three-level-all-moduli-check.json records actual source matrices for every small negative case, and the number of distinct closed bilateral neighbors. For instance at m=9, λ=4 there are 69 projective sources with only 136 available neighbors. At λ=2 all 216 requests of the full 108-source region are matched.

For the converse under a congruence lift use any deficient subset B. Reduction to SL₂(ℤ/m)/{±I} is onto from SL₂(ℤ/n) for m|n: elementary row operations generate the determinant-one group over each prime-power residue ring, CRT combines their elementary parameters, and the integral elementary generators lift. The reduction homomorphism has constant fiber size f. All closed neighbors of the full preimage of B sit over closed neighbors of B. Hence it has at most f|N[B]| targets for 2f|B| requests. In the positive cases the labeled base matching lifts on each fiber by the injectivity of multiplication by each chosen mark. This proves the sharp classification on saturated lifts as well.

Run node verify-unit-three-level-moduli.cjs to reproduce the new finite checks and actual small obstructions. The companion verify-three-lower-left-levels.cjs retains the prime construction and the integer-board checks.
