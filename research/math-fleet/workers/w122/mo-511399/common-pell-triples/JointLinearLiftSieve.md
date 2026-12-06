# When both linear lifts can be integral square inputs on a Pell row

On **158 of 184** coefficient rows of the three-parameter twisted family, the two prospective additional inputs cannot both give square values of the cubic at any signed Pell index that retains the regular fourth input. This excludes a specific route from the four constructed marks to six. Other choices of a fifth or sixth input remain open on these rows.

## The two tests

Use the integral parameter λ from 2 through 24, set μ=λ²−1, and let Tₖ+h√μ=(λ+√μ)ᵏ. At each λ we took the first eight positive k with μ dividing gcd(λ−1,2)²(h+1). This condition makes both moving heights integral. For the recurrence and constructed inputs see ThreeParameterTwistedFamily.md. Write S=(Pⱼ+Pⱼ₊₁)/2 and C=S²−μ. The two candidate extra inputs are

    x₊=(S−λ−2)/(2(λ+1)),     x₋=(S−λ+2)/(2(λ−1)).

The identity 1+C x=(1+x)(S−(λ±1))² at the respective candidate reduces the cubic-square test, for positive integral x with nonzero factors, to requiring 1+μh x to be a square. In particular both candidates would require

    2u²=2+(λ−1)h(S−λ−2),     2v²=2+(λ+1)h(S−λ+2).

Thus (λ−1)v²−(λ+1)u²=2μh−2. The certificate uses the individual square tests as well as the family identity. The known 666 at (1,8,28440881) is Dujella's example in the λ=3, h=1 slice. It uses one of these lifts. The joint test concerns using both in the same four-mark construction.

The regular fourth input is wⱼ/h, where μwⱼ=(h+1)PⱼPⱼ₊₁−μ(2h+1). The recurrence gives Pⱼ≡λ−1−2j mod h, also for negative j. Hence regularity requires h dividing 4(j+1)(j+1−λ). For any modulus M this imposes the same divisibility by gcd(h,M).

## Exhausting all signed indices

Put D=(Pⱼ₊₁−Pⱼ)/2. The pair (S,D) starts at (λ,−1) when j=−1. Advancing one index multiplies it by the matrix with rows (2h+1,2(h+1)) and (2h,2h+1). Its determinant is one. A period checked on the starting pair modulo an odd prime therefore applies to every signed index. The generation program finds the period by following the two coordinates. The independent verifier instead powers 2h+1+2√(h(h+1)) in the quadratic ring modulo each prime. If that power has coefficients a,b, the new pair from index −1 is (λa−(h+1)b, λhb−a).

At modulus 55,440, the verifier enumerates every regularity-compatible index residue. For each listed prime it checks that the certified period divides this modulus and removes candidates with either necessary nonresidue. This proves 66 rows immediately. On another 92 rows, an odd prime q dividing h and coprime to 55,440 restricts j modulo q to −1 or λ−1. At modulus 55,440q the verifier enumerates all lifts compatible with that congruence. It verifies each enlarged period and tests both squares again. Every certified row ends with zero surviving residues. A surviving modular residue supplies no integer-square claim.

| λ | Rows excluded for all signed j, out of eight | Pell indices k remaining after the certificates |
|---:|---:|---|
| 2 | 8 | — |
| 3 | 7 | 1 |
| 4 | 8 | — |
| 5 | 6 | 29, 41 |
| 6 | 8 | — |
| 7 | 8 | — |
| 8 | 7 | 503 |
| 9 | 8 | — |
| 10 | 7 | 197 |
| 11 | 5 | 29, 89, 149 |
| 12 | 6 | 571, 857 |
| 13 | 7 | 167 |
| 14 | 8 | — |
| 15 | 7 | 223 |
| 16 | 7 | 2039 |
| 17 | 8 | — |
| 18 | 7 | 1291 |
| 19 | 5 | 89, 269, 449 |
| 20 | 5 | 797, 2393, 3191 |
| 21 | 6 | 109, 769 |
| 22 | 7 | 3863 |
| 23 | 6 | 263, 659 |
| 24 | 7 | 3449 |

Run `node verify-joint-linear-lifts.mjs` for the independent replay. The JSON ledger records every prime used, the periods and all successive counts. It also records the 26 rows with no complete joint exclusion. Both implementations use exact integers for Pell heights and exact modular arithmetic.
