# All eight oriented nonmirror pairs

The public source endpoint is `Erdos132.StarEight.classified` in MannStarFinal.lean. It accepts finite rotations b,q,η in a common even cyclic group, with b,q different from 1, Re(b),Re(q)>1/2, |1−b−q|≤1 and 1−b−q=η·conj(1−b−q). It returns bq=1, or the exact signed orientation pair and phase exponent in the table below. The generator is fixed as exp(2πi/30). The last entry is a residue in [0,30).

| exponent of b | exponent of q | exponent of η |
|---:|---:|---:|
| -4 | 2 | 25 |
| -4 | 3 | 27 |
| -3 | 4 | 3 |
| -2 | 4 | 5 |
| 2 | -4 | 25 |
| 3 | -4 | 27 |
| 4 | -3 | 3 |
| 4 | -2 | 5 |

For the finite branch from mann-three-star.md, the left row's thirtieth-power tags are all 1. The right row's tags are all η³⁰. The sum on the left has strictly negative real part. Hence the power-1 fiber forces η³⁰=1 too. All three directions therefore have a canonical exponent. Monotonicity of cosine on [0,π] and cos(π/3)=1/2 identify the eight nonzero signed ray exponents exactly.

For unit b,q, the squared displacement minus one is
```
2 * ((1−Re b)(1−Re q) + Im b * Im q).
```
The first product is strictly positive because b,q differ from 1. Thus the physical length bound forces the ray imaginary parts, and hence their oriented exponents, to have opposite signs.

The characteristic-zero reflection equation is an integral Laurent-polynomial identity. Reduce exponents modulo 30 and apply cyclotomic-polynomial divisibility to specialize the identity at 23 modulo the prime 151. This is a genuine primitive order-30 root. The 1,680 candidate phase trials give exactly twelve nonmirror triples before the sign test, and eight afterward. ThirtyStarSieve.lean, ThirtyStarSplit.lean, and ThirtyStarAngles.lean contain the finite enumeration, the integral transfer and the angular index theorem respectively. This independently recovers the original eight-coordinate cyclotomic table in ThirtyDirections.lean. The new unconditional physical statement is presently a source candidate awaiting its pinned native check.
