# Four long-period quartic fibers and eight further complete fibers

For each integer $t\ge2$ set $B=t^2+2$ and $C=B^4-4B^3+5B^2-3B+1$. The four positive inputs already constructed for $(1,B,C)$ are

    B−1,  (t²−t+1)²−1,  (t²+t+1)²−1,  (t³+t)²−2.

Every positive integral input is one of these four at $t=25,42,43,44,46,47,49,59,64,71,72,89$. The first four had previously only bounded verification beyond their known inputs. Together with the earlier [quartic fiber enumeration](QuarticEffectiveFibers.md), this closes 41 of the 44 original parameters $2\le t\le45$, including every $2\le t\le34$. In this original interval only 35, 39 and 45 remain. The eight larger parameters here are individually complete.

## Recovering the last square classes without writing the fundamental unit

For a triple of coefficients and fixed squarefree multipliers $d_i$, a candidate must satisfy $1+a_ix=d_i y_i^2$. The existing finite support enumeration and prime-square tests cover every square class. For coefficient pair $a,b$ set

    H = 2abx+a+b,       k = b−a,       D = sf(ab d₁d₂).

The pair gives $H^2-DV^2=k^2$, with $V=2y_1y_2\sqrt{ab d_1d_2/D}$. Write $P+Q\sqrt D$ for the positive fundamental unit of norm one in $\mathbb Z[\sqrt D]$. The continued-fraction enumeration used in [the earlier verifier](../projective-grids/balanced-pell-orbits.mjs) represents every positive orbit by a solution with $k\le H<kP$, including $(k,0)$. Its congruence lines arise from positive square divisors $m\mid k^2$ and roots $z^2\equiv D\bmod m$. The existing routine enumerates these lines including the imprimitive cases.

For the four difficult classes the periods make the full integral unit unnecessary. Compute all continued fractions by the same integer recurrence as in the earlier verifier. Where the latter reads a convergent matrix to obtain $g(mA+zC),gC$, with $g=k/\sqrt m$, the compact calculation keeps the matrix modulo the selected modulus. It records either sign of each modular coordinate as represented by its nonnegative residue. It retains every representative of the earlier verifier and may retain representatives outside the original size sector. Enlarging the list preserves necessity.

There is an integer stopping criterion. For the unit's continued fraction, the numerator continuant is at most the product of $a_i+1$ for its partial quotients. If $b(v)$ denotes the binary length of a positive integer, this gives $P<2^{\sum b(a_i)+1}$. The implementation adds the binary length of $k$ and two guard bits. For each congruence line, the positive convergent denominators subsequently grow by $C'=a_i C+C_{\rm prev}$. A pair of lower bounds for $C,C_{\rm prev}$ is accumulated with a common power-of-two scale. When the first component reaches its integer threshold it can be replaced by one, the second by zero, and the scale multiplied by an integer power of two at most that component. Once the lower bound exceeds the upper bound on $kP$, no future denominator can represent a positive solution with $H<kP$, since $H>V=gC$. Norms of all recorded modular representatives are checked.

The scalar recurrence is exact without squaring machine-sized values of $\lfloor\sqrt D\rfloor$ inside the long loop. With reduced complete-quotient state $(p,q)$ and previous denominator $q_-$, put $a=\lfloor(\lfloor\sqrt D\rfloor+p)/q\rfloor$. Then $p'=aq-p$ and $q'=q_-+a(p-p')$. The first denominator and initial reductions use integer square roots and arbitrary-precision arithmetic. In the four archived cases all long-loop products and sums are within the exact integer range asserted by the verifier. For division the numerator is below $2^{50}$, so rounding cannot move a nonintegral quotient across the nearest integer. The second pass groups successive quotient matrices into small integer blocks and evaluates their products modulo several coprime factors. The full candidate-square tests still use integer arithmetic.

## Modular certificate

For each residue $x\bmod M$, retain $H\bmod M$ only when all three square-class congruences hold modulo every prime-power component of $M$. The result includes all lifts when $2ab$ is noninvertible. For each modular representative, iterate multiplication by the norm-one unit. The allowable exponents are periodic. When a prime modulus divides $D$, the first coordinate has period at most two if $P^2=1$ modulo that prime.

If necessary, repeat modulo additional prime powers on the surviving representatives. Any actual exponent has residues agreeing modulo the greatest common divisor of every two period lengths. Repeatedly discarding residues with no compatible partner is a necessary-condition sieve. Empty sets certify absence even for all signed exponents. This final step uses no logarithmic height cutoff.

| $t$ | Unit period for norm $+1$ | Congruence lines | Recorded representatives | First modulus | Representatives left after the first modulus |
|---:|---:|---:|---:|---:|---:|
| 25 | 24,806,350 | 3 | 5 | 27,720 | 0 representatives |
| 42 | 8,906,250 | 9 | 8 | 360,360 | 0 representatives |
| 43 | 22,670,498 | 15 | 23 | 360,360 | 9 representatives |
| 44 | 10,299,418 | 9 | 5 | 360,360 | 3 representatives |

At $t=44$, modulus 289 eliminates all three. At $t=43$ the complete replay uses 41, 59, 71, 73, 79, 181, 289 and 729. The smaller subsets below already suffice for the listed congruence lines when used with the first modulus. Each line is numbered from zero in the original congruence-line ordering.

| Lines at $t=43$ | Additional moduli |
|---|---|
| 1, 2 | 59, 71, 181 |
| 10, 14 | 73, 729 |
| 11, 13 | 41, 59, 79, 289 |

All other square classes go through the existing split, paired, or single-orbit solver. Each surviving input is checked in the original cubic by an exact square root. The JSON includes the complete input ordinates and per-class outcomes. Run `node verify-compact-quartic-fibers.mjs` for the full replay.
