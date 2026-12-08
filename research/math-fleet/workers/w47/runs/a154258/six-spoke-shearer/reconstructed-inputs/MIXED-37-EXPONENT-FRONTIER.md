# Mixed high powers of 37 on all eight core coordinates

Put P={7,11,13,17,19,23,29,31}. Keep all the internal periods dividing 6·∏P, all eight low pair links 6·37·q (q in P), and every pure period dividing 6·37^e. These families may be used together. In addition use any odd prime whose *exact* state period is 2mD·37^e, with m=1 or 3 and D a nonempty squarefree product of k primes in P. For each row below all such additional primes with e at least the entry in column k can be included simultaneously. Each row is a separate theorem.

| k=1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | Lower surviving fraction of the external two-index grid |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 5 | 9 | 11 | 15 | 17 | 18 | 19 | 19 | >0.0232 |
| 5 | 9 | 12 | 14 | 16 | 18 | 19 | 19 | >0.0361 |
| 6 | 9 | 12 | 15 | 17 | 18 | 18 | 18 | >0.0307 |
| 5 | 9 | 12 | 15 | 17 | 18 | 19 | 19 | >0.0985 |

In particular every support involving the ninth prime is available at every exponent from 18 onward in the third row. The theorem covers arbitrary finite choices of characteristics and forbidden residues in each family. Each lower bound is conditional on any fixed core tuple and an eligible even squared-index phase. Such phases are available for both input parities. The proof deals with all external digits at once, including their interaction with the first digit. There is no conditioning on a fixed first digit. Missing low mixed exponents remain outside these families.

## Prime count

Let n=37^e and h=mDn. For the modes above the Fibonacci characteristic splits, the squared eigenvalue gamma=alpha² has exact order h, and p≡1 mod 2h. Here alpha=(1+sqrt(5))/2. Every such p divides the positive integer P_h=alpha^(-phi(h)) Phi_h(gamma). This follows from the Lucas divisor product or the integral paired cyclotomic factors. If p divides h it cannot have this order. By the Möbius product, in natural logarithms the correction to phi(h) log alpha has absolute value at most sum over j≥1 of -log(1-gamma^(-j)). Writing z=gamma^(-1), this is bounded by z/(1-z)²=1. As log_2(alpha)<7/10, the binary logarithm of the product of K distinct such primes is below 2+(7/10)phi(mD)36n/37. Denote this upper bound divided by n by U.

The i-th candidate exceeds 2mDn i. Using K!≥(K/3)^K, whenever K≥cn with c>0 their product exceeds (2mD n²c/3)^K. Hence K/n is at most max(c,U/floor(log_2(2mD n²c/3))) when this denominator is positive. The independent bound U/floor(log_2(2mDn+1)) holds for all K. The verifier uses the smallest of these bounds for c=2^j, -20≤j≤36, and calls it C(n). For fixed m,D this function is nonincreasing in n because U decreases and each denominator increases (an initially nonpositive denominator simply contributes no bound).

## Fibers and total charge

In a fixed core cell each changing coordinate gives an independent uniform point of an order-n torus coset. The squared coordinate has multiplicity one since n is odd. The even ordinary coordinate is injective in its Fibonacci value: a collision at distinct x,x' would give xx'=-1, impossible for two elements of odd order. Every prime therefore costs at most 1/n of the grid. At most (7/(2mD)) n^(1/3) candidate characteristics satisfy p≤7n^(4/3), because p≡1 mod 2mDn.

For larger p use Theorem 4 of Corvaja and Zannier, *Greatest common divisors of u−1, v−1 in positive characteristic and rational points on curves over finite fields*, DOI 10.4171/JEMS/409, pp. 1940–1941. On the normalization described in ALL-CHARACTERISTIC-TOWERS.md the two separating independent functions have degrees 2n and 2n, with 2≤chi≤4. In the theorem's notation choose t=8/5. Then 8t³(4n²)² ≤ (65536/125)n⁴ < 686n⁴ < (p+4n)³chi. Every coset pair contributes a common zero after extending the constants. The resulting point bound is (4/t+t²/2)(16 n²)^(1/3)<(48/5)n^(2/3). This estimate holds uniformly in both the target residue and the fixed core tuple.

Put w=floor(cuberoot(n)). One layer costs at most 7/(2mD w²)+(48/5) C(n)/w. The first term may be omitted if 2mD>7(w+1), since already 2mDn>7n^(4/3). For the tail starting at n and including n·37^i, i≥0, the exact real cube roots increase by a factor greater than three. Thus the tail costs at most 63/(16mD w²)+(72/5)C(n)/w. No flooring loss accumulates in this argument: one first sums the bounds with the real cube root and only then replaces the initial root by w.

The finite part and tail are summed over both modes and all 255 nonempty subsets of P. The executable rounds every contribution upward to a multiple of 2^-96. For each row subtract this ceiling from 3016390037870461189587393/6464919715048544297549824, the previously proved fraction surviving all low pair links and the full pure tower. Uniform grid measure on the common highest prime power makes the subtraction valid without an independence hypothesis. Every positive remainder in the table follows by an integer cross-product.

For every fixed even modulus with odd prime divisors in one of the four families, all residue classes are locally admissible. The fixed-progression second-moment theorem therefore gives positive lower density of members with genuine prime representations and minimum witness height exceeding a constant times sqrt(log n). Here height is the minimum over eligible witnesses of max(s,t). The assertion about every individual n in A154258 remains open.

Run `node mixed-37-exponent-frontier.js` in this directory. The two input receipts are mixed-37-exponent-frontier.json and all-eight-links-to-37.json. The earlier exact-prime and discriminant certificates replay with verify-all-eight-links-to-37.js. These mathematical estimates have not been kernel-checked in Lean.
