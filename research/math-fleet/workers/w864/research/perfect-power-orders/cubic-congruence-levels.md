# A second congruence for a large prime-power component

Let k=vℓ^a with ℓ∤v and ℓ prime. If ℓ>16v^16 then every proper divisor d>1 of k⁴+1 satisfies

    v_ℓ(d−1) ≤ floor(12a/11),

with the sole possible exceptions the two algebraic factors 1+z and 1−z+z² when k⁴=z³. Those exceptional factors have valuation 4a/3 when present. This conclusion applies to arbitrary v and a. The accompanying finite gates also apply to small ℓ.

Write M=4a and w=v_ℓ(d−1). We first use the cube bound w≤M/3 from general-exponent.md. At w=M/3 take L=ℓ^w and b=v⁴. Since L≥ℓ>(b+1)², cube-boundary-rigidity.md forces exactly the two algebraic factors. Suppose therefore m=M−3w≥1. Put L=ℓ^w, b=v⁴ℓ^m; then k⁴=bL³. The complementary factor has exactly the same predecessor valuation w since w<M. Write the ordered factors 1+LA and 1+LB as before. In particular ℓ∤A. The preceding sharp rigidity excludes L≥(b+1)² even when k is a cube: its only possible A is the cube root of b, which is divisible by ℓ. Therefore 7w≤2M, since otherwise L≥(b+1)² under the prime-size hypothesis.

Assume now 11w>3M. Then w>m and w≤2m. Let c=b²/L, a positive integer. With A+B=jL, t=Aj−b, we have tL=A²−j, j≤b, and t<b. Because L>b (use ℓ>v⁴ and w>m), negative t is impossible. At t=0 we would have A³=b, contrary to ℓ∤A. Thus 0<t<b. Substitution gives

    t L j² = b² + 2bt + t² − j³.

Now tj²<4c, so t²<16c² and j³<8c^(3/2)≤8c². The identity modulo ℓ^m yields j³≡t² modulo ℓ^m. The inequality ℓ^(11w−3M)>16v^16 gives ℓ^m>16c². We conclude j³=t². Reducing the same identity modulo L now forces L∣2bt, since L∣b². But j≡A² mod L, so t=Aj−b is an ℓ-unit. The valuation of 2bt at the odd prime ℓ is exactly m<w. This contradiction proves the bound.

The implementation allows small primes as well. Its second test assumes w>m+v_ℓ(2), w≤2m and ℓ^m≥16c². These conditions imply L>b whenever ℓ^m≥16c²: with b²=cL they give L≥ℓ^m>c, hence L>b. Strict inequalities in the bounds on t² and j³ handle equality in the final threshold. The first test uses m>0 and L≥(b+1)² and only excludes the exact valuation under consideration. The gates do not discard higher valuations solely because a lower exact valuation fails.

Run `node cubic-congruence-levels.js`. The program validates the gates against 5160 valuations at proper divisors of k⁴+1 for every k≤500 and checks 30 parameter panels up to exponent 300. For the single prime power and multipliers 2,4,8 the separate Vieta classification gives additional information.
