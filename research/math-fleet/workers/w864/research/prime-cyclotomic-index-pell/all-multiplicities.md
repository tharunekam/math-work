# All multiplicities of a new prime

For each m in {24,40,48,56,72,80,88,96}, each prime q and each positive integer a, the whole cyclotomic value Φ_(m q^a)(3) is not k⁴+1. This includes the unbounded q² case left open in the positive Pell calculation.

## Two or more simultaneous negative Pell equations

The case q|m keeps the radical at most 96 and follows from the all-exponent radical certificate. Suppose q∤m. Then q is odd. Put r=rad(m), v=m/r, f=Φ_r, B=3^(v q^(a−1)), C=f(3^v), and E=f′(3^v). The hypothesis would give
    f(B^q)−f(B) = f(B) k⁴.
For q=2n+1 and each j from 0 through v₂(v)−1 consider
    L_j = 3^(2^j(q−1))+1 = (3^(2^j n))²+1.
An odd prime p dividing L_j is different from q, by Fermat if q≠3, and directly if q=3. It is different from 3 as well. If p does not divide v, C or E, then B≡3^v mod p. In fact 3^(2^(j+1)(q−1))≡1 mod p, and 2^(j+1)(q−1) divides v(q^(a−1)−1), also at a=1 when the latter is zero. Therefore f(B) and f′(B) are units at p. Since 2^(j+1) divides v, the exponent v q^(a−1)/2^j is even and prime to p. Lifting from −1 gives
    v_p(B^(q−1)−1)=v_p(L_j).
Hence B^q≡B mod p. In the factorization f(B^q)−f(B)=(B^q−B)H, the value H≡f′(B) mod p is a unit. It follows that v_p(L_j)=4v_p(k).

The squarefree part D_j of L_j consequently divides rad(2vCE). Also D_j≡10 mod 24, since the odd square 3^(2·2^j n) is 1 mod 8 and 0 mod 3 and the square cofactor is odd and prime to 3. Every odd prime dividing D_j is 1 mod 4, since it divides a square plus one. For t=2^j n this leaves a finite list of equations
    (3^t)²−D_j y²=−1.

## Each fixed negative Pell equation gives at most one exponent

If it is soluble, the smallest integral unit ε=x₀+y₀√D>1 of norm ±1 has norm −1. Division by least-unit powers shows that all positive solutions of norm −1 are odd powers ε^h. The first coordinate of the hth power is the integral polynomial P_h(x₀), obtained from P₀=1, P₁=X and P_(h+2)=2X P_(h+1)+P_h. For odd h it is divisible by X and has linear coefficient h. The exceptional x₀=1 forces D=2 and is excluded by D≡10 mod 24. If P_h(x₀)=3^t, then x₀=3^b with b≥1. For an odd multiplier prime to 3 the linear coefficient preserves v₃. Composition through P₃(X)=4X³+3X for each factor 3 gives v₃(P_h(x₀))=b+v₃(h). For h>1 the leading coefficient 2^(h−1) and nonnegative coefficients give P_h(x₀)>x₀^h≥3^(b+v₃(h)). Thus h=1. The continued-fraction bound from the positive Pell note applies to t, since the fundamental negative unit appears no later than the fundamental positive one.

For any odd p|D_j, 9^t≡−1 mod p. Its order o is even, o/2 divides t, and v₂(t)=v₂(o)−1. Disagreeing prescribed levels discard D_j immediately. For an auxiliary prime p with the same level, o/2|U|t and 9^o not congruent to 1 mod p², lifting gives v_p(9^t+1)=1+v_p(t). The squarefree part fixes its parity and can force an additional p into U. These are the divisibility certificates in the JSON ledger. For small remaining D the least negative unit is obtained by continued fractions.

## Joining the scales

For m=88 two individual cases at level v₂(t)=1 were left unresolved by the coarse divisibility bound. The next-scale constraint removes both. A solution with v₂(n)=1 would also require an admitted case at v₂(2n)=2, of which there are none. At level v₂(n)=0, the only possible exponent is n=1, so q=3. The radical cutoff v q^(a−1)<φ(r)(q−1) leaves a=1 and a=2. Direct integer fourth-root bracketing excludes both. At the other seven m there is already no admissible first-scale case. The machine-readable receipt preserves each degree of freedom and each exclusion. A local open row is used only when the other required scale bounds the intersection.

Run `node negative-pell-scales.cjs`. The eight values in the receipt each have `complete: true`. This proof concerns the stated entire cyclotomic values; the registered pseudoprime existence problem remains open.
