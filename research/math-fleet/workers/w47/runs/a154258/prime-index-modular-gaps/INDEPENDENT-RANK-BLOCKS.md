# Independent prime-rank blocks for all-classes Sun representations

Write (F_0=0,F_1=1) and (F_{n+2}=F_{n+1}+F_n). In a Sun representation the equation is (n=p+F_s+F_t^2) with (p) prime. The following result gives actual prime representations in an infinite family of arithmetic progressions. It allows arbitrarily many prime factors of a modulus, arbitrary powers of its prime factors, a prescribed squared index, and a prescribed residue of the ordinary index modulo 12.

## Simultaneous local support

Let `L` be any finite family of distinct primes ℓ≥7. Write Mℓ=F₂ℓ, where the subscript is 2ℓ. Choose any positive integer q whose prime factors all divide ∏ Mℓ. Their exponents in q are arbitrary. Fix integers r, a≥0 and t≥0, and use the progression of ordinary indices s=a+12j. For each ℓ let ωℓ count the primes dividing both q and Mℓ, and put P=∏ℓ. In every interval of P consecutive integers j≥0, at least

    ∏ (ℓ−2ωℓ)

choices give gcd(r−F_s−F_t²,q)=1. Every factor in this product is positive. There is also an exact product count. If Aℓ is the set of residues j modulo ℓ for which r−F_(a+12j)−F_t² is nonzero modulo every prime in that block, then precisely ∏|Aℓ| indices in each full period P work. If q=1 the conclusions use the usual empty product convention, or equivalently every index works.

**Rank and periods.** Strong divisibility gives gcd(F_(2ℓ),F_(2h))=F₂=1 for distinct indices in L. Each prime b|q therefore belongs to exactly one block. If b|F_(2ℓ) and b|F_d then b divides F_gcd(2ℓ,d). The only positive divisors of 2ℓ are 1,2,ℓ,2ℓ and F₁=F₂=1. Hence ℓ|d. For the Fibonacci matrix Q with rows (1,1),(1,0), Q^(2ℓ) is scalar modulo Mℓ. Its determinant is +1, so its scalar has square 1. In particular Q^(4ℓ)=I mod Mℓ. Therefore the entire ordered state (F_s,F_(s+1)) mod Mℓ depends only on j mod ℓ when s=a+12j.

**At most two exclusions per prime.** A repeated state mod b at two different residues j₁,j₂ among 0,…,ℓ−1 would imply b|F_(12|j₂−j₁|) by invertibility of Q: invert the first state evolution, then take the off-diagonal coordinate of the resulting repeated initial state. The preceding rank argument would force ℓ|j₂−j₁ because (ℓ,12)=1. Thus all ℓ ordered states are distinct mod b. To make b divide r−F_s−F_t², its first coordinate must equal the fixed x=r−F_t² mod b. Cassini gives

    y²−xy−x²=(−1)^a  mod b,     y=F_(s+1).

The monic polynomial has at most two roots in the prime field. Each yields at most one forbidden j mod ℓ. Taking the union over the ωℓ primes excludes at most 2ωℓ distinct j.

**Strictly positive count.** The primes 2,3,5,7 divide F₃,F₄,F₅,F₈ respectively. None divides F_(2ℓ), by strong divisibility. Thus 11^ωℓ≤Mℓ. The recurrence gives F_(2ℓ)<3^ℓ and 3<√11, so 2ωℓ<ℓ. The Chinese remainder theorem identifies a complete j-period modulo P with the product of the independent index positions j mod ℓ. Coprimality with q only tests the primes dividing q. This proves the exact product and the lower bound, including for arbitrary exponents of the modulus's primes.

## Actual represented integers and parity

Select an admissible j and set h=F_(a+12j)+F_t². The Dirichlet progression p≡r−h mod q contains infinitely many primes, and the fixed-modulus prime number theorem gives asymptotically X/(φ(q)log X) such primes p≤X. Hence the same asymptotic holds for the count of inputs n≤X in the particular seed family n=p+h, all of which are genuinely represented in the prescribed residue r. Since every q here is odd, both parities of n can be prescribed separately: choose a divisible by 3 or a coprime to 3 as needed, because F_s is even exactly when 3|s and all but possibly one of the chosen primes are odd. The same argument permits s,t both positive; if t is prescribed positive the periodicity in j makes s arbitrarily large. When t=0 the theorem explicitly allows that index in the displayed representation.

## Attaching to an already supported modulus

Let q₀ have any actual seed s₀,t with gcd(r−F_(s₀)−F_t²,q₀)=1. Let D be a common multiple of 12 and the period of the ordered Fibonacci states modulo q₀. Impose s=s₀+Dj. For any finite set of new primes ℓ≥7 with ℓ∤D, and any q as above on the corresponding F_(2ℓ) blocks, all the preceding statements hold for q₀q with the SAME t and the starting parity. The q₀ conditions stay fixed, even if q₀ has prime powers. For the new conditions, Dℓ is a multiple of 4ℓ; the ordered states have period ℓ in j and have no earlier repeat because gcd(D,ℓ)=1. This proves the assertion without requiring factor independence between q₀ and the extension. New primes can be chosen beyond every prime divisor of D.

The class of moduli has no uniform bound on its number of distinct prime factors. Since F_(2ℓ)=Fℓ Lℓ with Lℓ=F_(ℓ−1)+F_(ℓ+1), both factors exceed one and gcd(Fℓ,Lℓ)=gcd(Fℓ,2F_(ℓ−1))=1 as Fℓ is odd. Each full block contributes at least two distinct prime factors, and different full blocks are coprime.

## Exact checks

`node rank-crt-support.mjs` deterministically reproduces `rank-crt-support-results.json`. It directly counts all 17,017 global index residues for each of 27 choices of start, target and prescribed square index, and independently obtains the same number from the local product. A larger example uses the first 64 prime indices from 7 through 331 and alternating exponents 1,2,3 on the corresponding F_(2ℓ). Its modulus has 8,131 decimal digits and at least 128 distinct prime factors. For the displayed 38-digit target and t=29, the exact fraction of good residues per ordinary-index period exceeds 0.64659. A 133-digit ordinary index constructed by CRT is verified directly against the entire 8,131-digit modulus by fast doubling and an integer gcd.

The rank and finite-field inputs also appear in the preceding single-block proof `EVEN-INDEX-MODULAR-GAPS.md`. The recombination and all quantitative counts above have elementary proofs. The infinitude and the asymptotic for the genuine prime translates use Dirichlet and the prime number theorem in a fixed arithmetic progression, respectively. These are intermediate results on Sun representations, not a proof of representation for each n>300.
