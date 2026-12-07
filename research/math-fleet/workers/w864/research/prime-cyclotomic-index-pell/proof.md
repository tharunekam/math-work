# Filtering one new prime in a whole cyclotomic index

Fix m≥3 and put F=Φ_m, C=F(3), A=F′(3). For a prime q not dividing m the identity Φ_mq(3)=F(3^q)/C holds. For each of m=24,40,48,56,72,80,88,96 the quotient is never a fourth power plus one, over the entire infinite prime range. Seven of the eight conclusions also hold when q is raised to any positive power in the index. Only powers q² at m=88 need a separate argument for unbounded q. These exclusions use the actual cyclotomic values.

## From a polynomial difference to a Pell equation

Let q=2n+1 be odd. If the quotient is k⁴+1, then
    (3^q−3) H(3^q)=C k⁴,    H(X)=(F(X)−F(3))/(X−3).
At any prime p dividing 3^(2n)−1 and not dividing CA, p is different from 3 and H(3^q)≡H(3)=A mod p. Hence the valuation of 3^(2n)−1 is a multiple of four at p. In particular its squarefree part D divides rad(CA) and is coprime to 3. It satisfies D≡2 mod 3 and
    x²−D y²=1,    x=3^n.
The constants C,A are positive because 3 is to the right of the convex hull of the cyclotomic roots, and F is positive and increasing there. The progression q=2 adds no coprime-index case for the eight even m here.

For any fixed squarefree D>1 there is at most one positive n in this Pell equation: x must be the first coordinate of its fundamental positive integer solution. Indeed every norm-one positive integer solution is a power of the least unit x₀+y₀√D>1. Division by powers of the least unit proves this directly, since the inverse remains integral and the only norm-one positive unit in the half-open interval below the least unit is 1. Write x=T_j(x₀) with the usual Chebyshev polynomial. Even j cannot give a multiple of 3 because T_(2u)=2T_u²−1. For odd j, x₀ divides T_j(x₀), so x₀=3^b, b≥1. For odd u coprime to 3 the linear coefficient of T_u is ±u and all higher powers are at least cubic, giving v₃(T_u(x₀))=b. This coefficient follows by differentiating T_u(cos θ)=cos(uθ) at θ=π/2, or from the integral polynomial recurrence. The identity T₃(t)=4t³−3t raises the 3-adic valuation by exactly one when 3 divides t. Composition gives v₃(T_j(x₀))=b+v₃(j). For j>1, T_j(x₀)>x₀^j, by strict Jensen applied to the jth powers of the fundamental unit and its inverse. Then x>3^(bj)≥3^(b+v₃(j)), a contradiction to x being a pure power of three.

This already gives a finite effective algorithm for every fixed m. The following integer sieve avoids building very large fundamental units.

## Bounding and forcing the exponent

In the regular continued fraction of √D the complete quotient after the initial term is (√D+P)/Q with 0≤P≤⌊√D⌋ and 1≤Q<2√D. The division recurrence is periodic after the initial term, giving period length at most 4D by counting pairs. The classical Pell continued-fraction theorem places the fundamental positive solution within the first two periods. All partial quotients are ≤2√D. The convergent recurrence gives x₀≤(2√D+1)^(8D+2). Therefore
    n ≤ (8D+2)(bitlength(D)+2).
The deliberately coarse upper bound uses log₃(2√D+1)≤bitlength(D)+2.

Start with a certified multiple U dividing n. For each odd p|D, ord_p(9) divides n. Also 2 divides n when D is odd, by v₂(9^n−1)=3+v₂(n). Take the least common multiple of these requirements. For each auxiliary odd prime p with o=ord_p(9) dividing U and 9^o not congruent to 1 mod p², lifting the exponent gives
    v_p(9^n−1) = 1+v_p(n).
The parity equals one exactly when p|D. If v_p(U) has the wrong parity, pU still divides n. At p=2 apply the same parity rule directly via the prior identity. Repeated forced factors either take U above the proved bound for n or leave a residual Pell equation. Each receipt lists the initial orders, every forced factor, the final U, and the upper bound. Only necessary divisibilities are used.

## Complete families

Factoring CA and keeping D≡2 mod 3 leaves 604 squarefree cases for the eight bases. The forced divisibilities exclude 595. Eight of the remaining cases have D=2 with fundamental x=3, and one has D=5 with fundamental x=9. This gives q=3 or q=5. Five coprime quotient evaluations survive to the fourth-root test, and each lies strictly between consecutive fourth powers after subtracting one. Run `node prime-index.cjs` for the complete JSON ledger.

For coprime q and index m q^a, put r₀=rad(m), v₀=m/r₀. Then r=r₀q and v=v₀q^(a−1). For m=24,40,48,72,80,96 one has v₀≥φ(r₀), so a≥2 violates the previously proved v<φ(r). For m=56 one has v₀=4 and φ(r₀)=6. If a≥2, the sharper inequality 3^v≤2+2^(φ(r)+1) would give 81^q≤2+2^(6(q−1)+1), which fails. If q already divides m the radical remains ≤96, covered by the all-exponent radical certificate. For m=88, v₀=4 and φ(r₀)=10 so a≥3 gives 4q²≥10(q−1) and is likewise impossible. This leaves only the m=88, a=2 case among the stated multiplicities. None of these whole-value results settles a general proper divisor of 3^h−1.
