# A proportional gap in every sufficiently large Fibonacci shell

Let φ=(1+√5)/2 and ψ=(1−√5)/2. For every integer n≥20 the closed interval

    [(1439/1000) φ^n, (1440/1000) φ^n]

contains no positive difference between two shifts F_s+F_t². All four indices may be arbitrary nonnegative integers. In particular two inputs at any integer distance in this interval cannot have admissible representations using the same prime, or even the same additive summand. Each interval has length φ^n/1000.

## Reducing to four powers

Binet's formula gives

    5F_s = √5 φ^s − √5 ψ^s
    5F_t² = φ^(2t) − 2(−1)^t + ψ^(2t).

For a positive difference d write 5d=S+e. The leading sum S has one slot of each form +√5 φ^a, −√5 φ^b, +φ^c, −φ^d', where the exponents are nonnegative integers. The conjugate and parity terms satisfy |e|≤2√5+6<11, using |ψ|<1.

Delete any nonempty group of leading terms whose sum is zero and repeat. This preserves S. Each of the original four slots is now either present or zero. If every term were deleted, 5d<11 would contradict the proposed lower endpoint for n≥20. The remaining sum has no nonempty vanishing subsum.

## Bounding the largest surviving exponent

Write E for its largest exponent. In decreasing exponent order take the initial block until the first adjacent exponent drop of at least 11. If all drops are smaller this is the entire list. The smallest exponent m in this block satisfies m≥E−30, since there are at most three drops of size at most 10.

Divide the block sum by φ^m to obtain a nonzero algebraic integer α in ℤ[φ]. Its conjugate has absolute value at most 4√5 because the conjugated powers now have nonnegative exponents. The norm is a nonzero rational integer. Hence |α|≥1/(4√5). Any omitted tail has absolute value at most 4√5 φ^(m−11), which is less than φ^m/(8√5) because φ^11>(8/5)^11>160. Consequently

    |S| ≥ φ^(E−30)/(8√5).

If d is in the proposed interval, |S|≤7.2φ^n+11<8φ^n. An exponent E≥n+44 would imply φ^14<64√5<144, contradicted by (8/5)^14>144. Every surviving exponent is therefore at most n+43.

## Finite computation in the quadratic field

Divide S by φ^n and replace every term with exponent smaller than −32 by zero. Call the result T. There are at most four discarded terms. Together with the Binet error this gives

    |T−5d/φ^n| ≤ 4√5 φ^(−33) + 11φ^(−n)
                 < 9(5/8)^33 + 11(5/8)^20 < 1/1000.

Each retained exponent now lies between −32 and 43. With A={0}∪{φ^j:−32≤j≤43} and P={√5 x+y:x,y∈A}, the four original signs imply T∈P−P even after deleting terms.

The script binet-gap.mjs enumerates P in ℤ[φ]. It obtains 5,713 distinct elements. For each q∈P it searches the sorted list P for the first p with p−q≥7.194. The least such difference over all q is 25−11φ, which exceeds 7.201. The greatest difference below 7.194 is −64+44φ. The complete finite set P−P therefore avoids [7.194,7.201].

For the proposed d, however, 5d/φ^n belongs to [7.195,7.200]. The error bound places T inside the excluded interval, a contradiction.

## Reproducing the arithmetic

Run `node binet-gap.mjs` to obtain binet-gap.json. The computation represents every field element by the integer pair (a,b) for a+bφ. It compares signs exactly by writing 2(a+bφ)=(2a+b)+b√5 and comparing integer squares when necessary. It checks the rational bounds for the omitted terms by clearing denominators. No floating-point approximation is used in the field arithmetic. This proof and its executable finite certificate are independent of the separate bounded-index reduction and its Lean implementation.
