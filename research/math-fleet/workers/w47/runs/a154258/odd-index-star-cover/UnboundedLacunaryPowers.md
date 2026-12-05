# Infinite lacunary prime-power periods cannot cover either Sun parity

Let P be any finite set of odd primes. Suppose for every p∈P its Fibonacci state period T_p divides 6q^a for some prime q≥7, and write a=v_q(T_p)>0 for its actual exponent. For each fixed q, suppose its distinct occurring exponents a₁<a₂<⋯ obey a_{j+1}≥2a_j. The number of primes, the number of spokes q and the largest exponent are unrestricted. For every choice of forbidden residues c_p, **every fixed squared index t≥2 admits infinitely many linear indices s≡4 mod 6 with F_s+F_t² different from c_p for all p**. Thus no modulus supported on this family carries a counterexample progression of either parity. One may fix t=3 for even inputs and t=2 for odd inputs. This includes exponents 1,2,4,8,16,… with no cutoff.

## A single forbidden class per prime

The old odd-order injectivity proof at `c1833dc55a8345bcb252bde7e173fd7da4ddcb60` shows F_s is injective modulo T_p on indices divisible by the full two-primary part of T_p. Since T_p divides 6q^a, this part is at most 2. With s=4+6u, the Fibonacci state therefore traverses q^a distinct first-coordinate values and returns with period q^a in u. For any fixed t, at most one residue class of u modulo q^a is forbidden by p. The base has no odd prime with period dividing 6 since gcd(F₆,F₇−1)=4.

Write N(q,a) for the number of odd p whose period divides 6q^a but fails to divide 6q^{a−1}. In particular q^a divides T_p. For p≠5 the characteristic roots of the Fibonacci matrix have product −1. In the split case T_p divides p−1, and in the nonsplit case Frobenius interchanges the roots, giving T_p | 2(p+1). The exceptional prime 5 has period 20 and cannot occur. Thus q^a divides p−1 or p+1, and the odd prime p is at least 2q^a−1.

For m=6q^a every such p divides every entry of Q^m−I, where Q is the Fibonacci matrix. The square of their product divides |det(Q^m−I)|=L_m−2<φ^m. It follows that
$$
\frac{N(q,a)}{q^a} < \frac{3\log\varphi}{\log(2q^a-1)}
\le \frac{3\log\varphi}{a\log q}.
$$
For a finite family of levels on the same q, if the sum of these individual forbidden proportions is below one, some u modulo the largest q^a escapes the entire spoke.

## All q and all exponent sizes

If q≥19, the doubling hypothesis gives Σ_j 1/a_j≤2, hence total cost is less than 6 log φ/log q<1. Here φ<13/8 and (13/8)^6<19. If q≥7 and the smallest exponent is already ≥2, the sum is at most one and the same argument works because φ³<7.

It remains to consider a first exponent 1 when q is 7,11,13 or 17. Exact factorizations of gcd(F_(6q),F_(6q+1)−1) into 4 times odd primes are as follows.

| q | G_(6q) | Odd factors |
|---|---:|---|
| 7 | 24476 | 29, 211 |
| 11 | 7881196 | 199, 9901 |
| 13 | 141422324 | 79, 521, 859 |
| 17 | 45537549124 | 919, 3469, 3571 |

For q=11,13,17 the first level costs at most 3/11. The remaining reciprocal exponents sum to at most one and cost less than 2/3, since φ^9<11². For q=7 the first level costs 2/7. The next exponent is at least 2; its cost is below 1/3 by φ^9<97=2·7²−1. The remaining exponents start at ≥4 and their reciprocals sum to at most 1/2. This costs less than 3/8 by φ^4<7. In total the exceptional q=7 costs strictly less than 2/7+1/3+3/8=167/168. All the stated comparisons follow with rational powers of 13/8, as checked in the accompanying script.

For each of the finitely many q choose a surviving residue of u modulo its largest occurring q-power. These moduli are pairwise coprime; CRT supplies one simultaneous class of u, hence infinitely many positive s≥2. The fixed phase gives F_s odd, and the two specified t values give the desired opposite shift parities. A fixed reduced prime progression relative to such a shift also gives represented integers arbitrarily far out in every compatible residue class of the original modulus, by Dirichlet.

The proof works more generally with the displayed prime-by-prime costs for any exponent set whose total cost on each spoke is below one. This result is independent of the separate finite exponent-nine computation. No complete Sun root or actual prime for an individually prescribed n is asserted.
