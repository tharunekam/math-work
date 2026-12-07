# Every symmetric affine congruence of effective modulus at least seven

Let m divide n. Suppose the four coefficients of a linear functional ℓ on two-by-two matrices modulo m generate the unit ideal. For **every m≥7**, every scalar λ and every subset X of the original signed group SL₂(ℤ/n) satisfying ℓ(x)∈{λ,−λ}, there is an injection from two labeled copies of X into its closed bilateral neighborhood using the original marks. The threshold is sharp for an assertion uniform in the functional: at m=6 the bare entry c=±1 has 36 projective sources but only 67 projected targets. This is a statement about the original marked group, not a parabolic-quotient word metric.

Consequently a signed upper tail U_j contained in such a symmetric matrix section satisfies g_(j−1)≥|U_j|, with no restriction on its total population, on its paired or split signs, on matrix entries being units, on λ being a unit, or on primeness of the congruence. For a nonprimitive form, divide the modulus and the four coefficients by their gcd and divide λ by the same integer when possible. If it does not divide λ the region is empty. These operations specify the effective modulus in the title.

## Primitive bottom row over the three small prime powers

Write ℓ(x)=tr(Lx) and first assume λ is a unit. Divide L by λ. Work at q=8,9,25 with trace values ±1. If the bottom row of L is primitive, then **right** marks suffice irrespective of det L. Left multiplication by L commutes with these marks; invertibility of L will not be needed. Write M=Lx=(a,b;c,d). On each right T-cycle of actual signed matrices the trace of M advances by c and c stays fixed.

For c=0, give the selected point its original location and its right S-image. The bottom row of M remains primitive, since x is invertible. Thus d is a unit and the reserved S-image has unit lower-left entry d and lower-right zero. The two upper assignments are disjoint and each is injective on the actual matrices.

For nonzero nonunit c, the trace has additive period K=q/gcd(c,q)≥2. On each period it can select at most two residues. If it takes both +1 and −1, then gcd(c,q) divides 2 and K≥4. In a cycle of length ≥4 two adjacent residues take their exterior ends, and two nonadjacent residues take their positive shifts, for a second copy disjoint from the original pair. A single selected residue can always take a neighboring residue. Repeating this labeling through the actual finite T-cycle is injective. Its lower-left coordinate c avoids every upper reserve.

For unit c, choose a sign orientation of the first column up to simultaneous negation. The trace has period q and selects two sites. Deleting one reserved site still leaves at least four targets for nonadjacent sources: the closed three-site neighborhoods have at least five distinct positions for q≥5. The same is true for adjacent sources if the blocked site is outside their four positions. A potentially blocked site must have lower-right zero, and it can be an upper S-image only when c+det(L)/c equals ±1. This follows directly from the upper predecessor and determinant, even when det L is a zero divisor. When necessary these tests may conservatively block any such site in the actual T-cycle; each trace occurs only once per period.

Adjacent sources require c=±2. This never occurs among unit c for q=8. At q=9,25 take the sign orientation c=2; the only remaining cases are det L=−2 or −6 and a∈{−3,−1,1,3}. Use the same exceptional right S assignment as in the prime theorem. Choose the sign of the source trace ε giving d=ε−a=±2. The supplementary S-image has lower-right −a≠0, lower-left ±2 and trace −4,−2 or 0. At **both** 9 and 25 those values avoid {±1,±3} up to sign, so no regular T-target can coincide, and there is no collision with upper reserves. S is globally injective on actual sources even if L is not. The remaining one and two requests in the affected cycle use the three unblocked T-positions. This gives the asserted labeled matching. Transposing and swapping the two coordinates on both sides takes left marks to right marks; it replaces L by P Lᵀ P for P the coordinate-swap matrix. The result therefore applies using left marks when the first column of L is primitive.

At q=pᵉ∈{8,9,25}, if both the bottom row and first column fail primitivity, then L=(u,v;w,z) has u,w,z divisible by p and v a unit. The exact finite checks below cover **every** such functional and both signs of the unit scalar (scaled to 1). No assumption that these matrices have rank one over the prime-power ring is made.

## Finite divisors and the arbitrary-modulus deduction

For m≥7, either some prime p≥7 divides m or one of 8,9,10,12,15,25 divides it. Indeed, absence of 8,9,25 and larger primes implies m divides 60, and every divisor of 60 exceeding six is divisible by 10,12 or 15. The earlier all-prime theorem covers all coefficient matrices nonzero modulo a prime p≥7. For the three prime powers use the two primitive-row/column arguments and the remaining finite counts. At 10,12,15 the finite verifier uses all primitive L directly. Thus every unit scalar at every effective modulus m≥7 is covered by lifting a deterministic choice of actual marks from one of these divisors.

If an odd prime divides both m and λ, reduce to the zero singleton there. That result applies to every nonzero coefficient matrix. If 4|m and λ is even the two signs give a single residue modulo four and the all-coefficients singleton theorem applies. The only nonunit case left has v₂(m)=1, λ even, and its odd part coprime to λ. Use the already proved unit result at the odd part when it is ≥7. For m≥7 the only other case is m=10 with λ=2,4,6 or 8; multiplication by a unit reduces its sign pair to ±2. This is the additional finite case below.

| Effective divisor | Scaled scalar | Coefficient classes checked up to sign | Distinct assigned targets summed over tests |
|---:|---:|---:|---:|
| 8 | 1 | 128 | 16,384 |
| 9 | 1 | 81 | 13,122 |
| 25 | 1 | 1,250 | 1,562,500 |
| 10 | 1 | 4,680 | 720,000 |
| 10 | 2 | 4,680 | 630,000 |
| 12 | 1 | 9,600 | 1,990,656 |
| 15 | 1 | 24,960 | 9,720,000 |

The 45,379 cases explicitly reconstruct each projective determinant-one group and each region, then match both copies by augmenting paths in the actual seven-position closed bilateral graph (self, the two S sides, both directions of T on each side). There are 14,652,662 matched requests in total. The sign quotient is faithful for this purpose: a successful labeled matching lifts to both physical signs. Conversely the complete signed preimage of any deficient projected subset is deficient upstairs too. The checker also reports every failing primitive coefficient/level combination below seven. At m=5, for example, 24 of the 312 coefficient classes fail for each nonzero sign pair, while every zero section succeeds. At m=6, 82 of 600 fail for ±1 and 120 fail for ±2. These are finite matching statements; a failed uniform region need not be an actual terminal set.

## A direct construction on bare unit sheets

For the special sheet c=±λ with λ a unit the earlier explicit grid paths actually work at **every integer m≥13**, even with zero divisors. In their coordinates τ=λ⁻² and α=a/c, β=d/c, the tests avoid {±1} for the three residues α,β,αβ−τ. Only the vertical and horizontal path selections used a field in the first proof. Three consecutive values of a nonconstant arithmetic progression modulo m≥5 cannot all lie in {±1}: if its step s and 2s are both nonzero the three are distinct, and if 2s=0 a repeated pair of distinct ±1 would imply s=±2 and m|4. Thus for α outside {0,±1} the three candidate heights still contain a free endpoint, and the same argument treats the turns at heights 5 and 6. The two signed height bands remain disjoint at m≥13. At 7–12 the finite determinant-one checks give the same bare unit conclusion; the closed sizes at 4,5,6 are respectively 24,46,67 for c=±1, below twice 16,25,36.
