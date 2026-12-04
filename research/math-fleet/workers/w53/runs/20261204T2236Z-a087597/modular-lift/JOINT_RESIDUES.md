# Every pair of residues occurs away from 2 and 5

Let q≥1 be coprime to 10. Given residues r and y modulo q, there are arbitrarily large positive integers n such that n≡r and D(T(n))≡y modulo q. The output has exactly one fewer decimal digit than the triangular input. We can at the same time require arbitrarily large powers of 10 to divide n, T(n) and D(T(n)). In particular every joint finite congruence condition on the index and the output away from 2 and 5 is attained by true triangular inputs. For the registered problem the remaining condition is that the output be an ordinary triangular number.

## Free choice of the two residues

Use the separated-block expansion of STRONG_DIVISIBILITY.md. Give A blocks of the index coefficient 4, B blocks of coefficient 8, and q blocks of coefficient 2, with a 2 last. All powers of ten at block locations will be 1 modulo q. The number of 2 blocks is zero modulo q. The top block of the triangle is a single digit 2, giving a boundary correction of −20 in ten times D. With s=A+2B, direct block counting in Z/qZ gives

    n ≡ 4s,
    10D(T(n)) ≡ 78s² + 32s − 20B − 20.

Indeed the constant and linear contributions of one coefficient 4 or 8 to the padded differences are 110 and 356. Their respective unordered internal pair counts are weighted by 156 and 624, and their cross pairs by 312. Thus the sum before the boundary is

    110A + 356B + 78A(A−1) + 312B(B−1) + 312AB
    = 78(A+2B)² + 32(A+2B) − 20B.

The contributions involving coefficient 2 vanish modulo q including its same-class pairs, since q is odd. Choose s by 4s≡r, then choose B by 20B≡78s²+32s−20−10y, and choose A≡s−2B. Both divisions exist modulo q. Taking 0≤A,B<q gives at most 3q−2 blocks and at least one block. For q=1 take A=B=0. This proves the congruences independently of the size of the exponents.

## A polynomial bound for decimal length

Put t=A+B+q and choose an odd prime p>t, with p≤2(t+1) by Bertrand's postulate. For i=0,…,t set

    bᵢ=2pi+(i² mod p),  eᵢ=N bᵢ.

Here the residue lies in [0,p−1], N≥4, and 10ᴺ≡1 modulo q. Use exponents e₁ through eₜ for the index. All pair sums bᵢ+bⱼ for 0≤i≤j≤t are distinct. Equality first fixes i+j by division by 2p, since the two remainders sum to less than 2p. Reduction modulo p fixes i²+j², hence ij. Therefore the two unordered pairs are the roots of the same monic quadratic over Fₚ. Their integer representatives lie in [0,t] with t<p, which fixes the pair. The pairs involving i=0 account for the isolated linear blocks in the triangle. Thus all needed exponents are at least N positions apart and are strictly ordered within the index. This uses the classical Erdős–Turán Sidon construction; the elementary argument here supplies every needed property.

Any sufficiently large N divisible by ord_q(10) works, taking the order as one for q=1. In the unconstrained case N can be chosen ≤4·max(1,ord_q(10)). The resulting T(n) has at most 2N(2pt+p)+1 digits, hence O(q²·max(1,ord_q(10))) digits. To obtain a requested common factor 10ᵏ take N≥k+2. Then n is divisible by 10ᴺ, T(n) by 10ᴺ/2, and D(T(n)) by 10^{N−1}. Increasing N preserves both residues and makes the examples arbitrarily large. The top coefficient 2 is followed by a zero, so the leading digit of D is 2.

The examples in the preceding zero-residue construction are the special case r=y=0. The number and theorem require q coprime to 10; the construction fixes the base-prime components at zero. The result concerns a different input for each prescribed condition. It gives no conclusion about how many outputs are triangular over the integers.
