# The fixed square class for a first pair (1,4Q)

For every positive Q write Q=d m² with d squarefree. A positive height x satisfies

$$
(1+x)(1+4Qx)=d y^2
$$

with integral y if and only if Q=(x+1)Lₙ² for a positive integer n, where L₀=0, L₁=1 and Lₙ₊₁=(4x+2)Lₙ−Lₙ₋₁. In particular x+1=d t² for a divisor t of m, and 1+4Qx is individually square. Index n=1 gives x=Q−1 when positive. For all other solutions 4tx<m.

## Descent

Set B=4Q and H=2Bx+B+1. From H²−(4dmy)²=(B−1)², the positive smaller odd factor ℓ=H−4dm|y| has ℓ≤B−1. Its partner is (B−1)²/ℓ. Hence x+1=(B−1+ℓ)²/(4Bℓ), maximized at ℓ=1 on this interval, giving x≤Q−1. Also d|x+1 since 1+4Qx≡1 mod d. Put k=(x+1)/d≤m². Then

$$
y^2=m^2(2dk-1)^2+k-m^2.
$$

Write e=m(2dk−1)−|y|. It is nonnegative and at most m/(2x+1)<m by rationalization. Direct expansion gives k(1+4dme)=(m+e)², or m²−(4dk−2)me+e²=k. If m≥e>0 then k<m since (m+e)²≤4m²<m(1+4dme); equality m=e is impossible. The other integral root m'=(e²−k)/m satisfies 0≤m'<e: its numerator exceeds −m, and e²−k<me. Descent ends with e=0, so k=t². Reversing the monic recurrence gives m=tLₙ. For n≥2 this is at least (4x+2)t. Conversely if Q=(x+1)Lₙ² then 1+4Qx=1+4x(x+1)Lₙ² is the square of the integer Tₙ(2x+1), by the Pell identity Tₙ(z)²−(z²−1)Lₙ²=1. This proves both directions.

## The family Q=h²+1

The fixed input h² lies in the class d. Every other input in that class must satisfy

$$
h^2=(x+1)L_n^2-1,\qquad 1+4x(h^2+1)=T_n(2x+1)^2,\qquad n\ge2.
$$

Square x=q² is impossible here: x<h² and the second expression lies strictly between (2qh)² and (2qh+1)². Every prime dividing either Lₙ or x+1 must be 2 or 1 mod 4, since both divide h²+1. In fact Lₙ must be odd and 4 cannot divide x+1. Thus x≡h² mod 8 and x mod 8 is 0,1 or 4. The recurrence implies Lᵣ|Lₙ when r|n, by the ordinary Lucas addition identity. It also gives Lₙ even for even n and Lᵣ≡r mod 4 for odd r. Therefore n is odd with no prime divisor 3 mod 4, so n≡1 mod 4. The smallest possible nontrivial n is 5.

The verifier considered every positive x≤10,000,000 without any bound on h or n. It removed 3,162 square inputs and another 8,769,722 by the elementary restrictions. For each other x it tested every still-admissible residue of n modulo 5,040. At each odd prime p, reduce the pair (L₀,L₁) modulo p and iterate to the first (0,±1), giving a period for Lₙ². Only periods dividing the chosen index modulus are used. The table rejects precisely those index residues for which (x+1)Lₙ²−1 is a quadratic nonresidue. With primes through 2,500 this fully eliminated 1,227,099 inputs. The remaining 17 passed through the same independent period calculation modulo 55,440, with primes through 5,000, which eliminated every remaining residue. Direct quadratic-residue arithmetic is sufficient for each exclusion.

Since Lₙ increases in n and x for these positive inputs, any hypothetical exception has x≥10,000,001 and n≥5. Substitution into (x+1)L₅²−1 gives h≥8,095,436,476,834,141,064,766,333,999,757,075. The rounded bound follows by integer square root, with the exact integer in the receipt. Independently we factored the square parts of all h²+1 through h=10,000,000, enumerated x≡−1 mod d with 2x<m and excluded every such extra. A separate brute-force comparison on all 120,000 pairs Q≤1,200, x≤100 recovered the same three nontrivial solutions as the recurrence, alongside 100 fixed controls.

Run `node fixed-square-class.mjs` and compare with the JSON receipt. The result describes this particular square class. Values in other square classes can still produce further marked inputs on a specified cubic.
