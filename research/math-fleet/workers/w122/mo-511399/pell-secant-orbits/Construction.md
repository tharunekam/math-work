# Two Pell neighbors and a fixed positive input

For integers 0<a<b and a positive integer x with A²=1+ax and U²=1+bx, the following construction produces a third coefficient together with another positive input. Both quantities must pass the indicated integrality conditions. The specializations below give infinite primitive four-input families, including two previously published five-input curves.

Andrej Dujella's 2026 problem list already records infinite four-input families with coefficient pairs (1,8) and (k²−2,k²−1). Those pairs also occur in the constructions below. The problem list credits the five-input triple (1,8,28440881) to Dujella and (5,24,3749) to Vinko Petričević. The calculations here provide the shared secant formulas, the fixed-height classification and the unbounded-height specialization. [Problem 1.5, page 2](https://web.math.pmf.unizg.hr/~duje/pdf/open2.pdf) and [MathOverflow 511399](https://mathoverflow.net/questions/511399).

## Two elementary square identities

Let p,q be relatively prime positive integers and S=qU+pA. Put ℓ=bq²−ap² and suppose ℓ≠0. Define
C₁=(bS²−ℓ)/p² and C₂=(aS²+ℓ)/q².
Then p²(1+C₁x)=(SU−q)² and q²(1+C₂x)=(SA−p)², by substitution. If a second point A′²=1+ay, U′²=1+by has S=qU′−pA′, the same identities hold at y, with SA′+p in the second square. Thus integral positive coefficients and two positive integral heights give integer squares.

To select the second point, take a positive integral norm-one unit u+v√(ab) with v>0 and use U′=uU+bvA and A′=avU+uA. These preserve aU²−bA²=a−b. The ratio p/q=(u−1)/(av)=bv/(u+1) ensures qU+pA=qU′−pA′. The new height is integral because A′²≡1 modulo a and U′²≡1 modulo b. Alternatively two individual-square points determine the rational ratio (U′−U)/(A+A′); the search tries the signed choices with nonzero numerator and denominator.

Write T=apU+bqA. Then T²−abS²=ℓ(b−a). For ℓ>0 the only possible constant positive heights for C₁ giving square products identically over this conic are M=p²/ℓ and L=aM/b. Indeed for constant x the product is a nonzero scalar times a quadratic in S² of degree one. Its square class in Q(S) must be either trivial or the class of abS²+ℓ(b−a), by sign conjugation in the quadratic function field. Thus it is proportional to S² or to abS²+ℓ(b−a). These two possibilities give M and L. The remaining factors give exactly the tests that 1+bM and 1+aL respectively be rational squares. When M and L are both positive integers the latter test is impossible. Write a=gA₀,b=gB₀ with coprime A₀,B₀. Then M=B₀m and z=gm is a positive integer. Because (p/q)²=B₀²z/(1+A₀B₀z), the coprime factors z and 1+A₀B₀z have square product. Thus z is square and 1+aL=1+A₀²z lies strictly between consecutive squares. This classification concerns constant heights on the indicated conic.

## The constant height one

If M=1, write a=tq²−1 and b=tp². The coefficient is C₁=tS²−1. The condition for the fixed mark is that 1+b be square. The regular input, when integral, is R=(S²−q²−p²)/(ap²). It works because C₁=a+b+abR. Two individual-square integral neighbors imply p divides 2a. In fact their signed first square roots differ by 2aS/p, and S is coprime to p since b is divisible by p². Integral R implies S²≡q² modulo p². Expanding S=qU+pA and using U²≡1 modulo p² gives p dividing 2A. As gcd(a,A)=1, this proves p divides 2. Since a<b and gcd(p,q)=1, the only possibilities are (p,q)=(1,1) or (2,1). This exhausts the stated fixed-one, regular and two-neighbor mechanism for C₁.

For (p,q)=(1,1) take consecutive coefficients a,b=a+1. Put s₀=0,s₁=2 and sₙ₊₁=(4a+2)sₙ−sₙ₋₁. Neighboring terms s,t satisfy s²+t²−(4a+2)st=4. Thus 1+a st=(s−t)²/4 and 1+b st=(s+t)²/4. For C₊=b s²−1 the third square at st is [s(s+t)/2−1]². For C₋=a s²+1 it is [s(s−t)/2−1]². For s=sₙ with n≥2 the two neighbors give positive distinct heights. On the plus pencil, 1 works when a+2 is square and (s²−2)/a works when integral. Since sₙ≡2n modulo a, taking a=4n²−2 satisfies both conditions. The lower neighbor height is less than (s²−2)/a, because t≤s/(4a+1), and the upper neighbor height exceeds it. Both neighbors exceed 1 for n≥2.

For (p,q)=(2,1) take any odd m≥3, a=(m²−5)/4 and b=4(a+1)=m²−1. With odd S,Z satisfying Z²−a(a+1)S²=3a+4, set c=(a+1)S²−1. The fixed mark is 1. The two neighbors are x±=((Z±aS)²−4)/(4a). On the integral orbits from (S,Z)=(3,3a+2) and (1,a+2), these arise from individual-square heights as above. The positive regular height is (S²−5)/(4a) whenever integral. The unit 2a+1+2√(a(a+1)) sends (S,Z) to ((2a+1)S+2Z,2a(a+1)S+(2a+1)Z). On the first orbit Sₙ≡3+4n modulo a, so every n with 3+4n≡m modulo a yields regular integrality; odd S accounts for modulus 4. At large n all four are distinct. In fact the limits of 4a x±/S² are (√(a(a+1))±a)², one below 1 and one above 1. The odd first coefficient is coprime to b.

Two published five-input specializations occur here. At (a,b,c)=(1,8,28440881) the extra mark is 666, along with 1,609960,3555109,20720703. At (5,24,3749) it is 145, along with 1,7,31,3432. The extra heights satisfy 1+bx=73² and 59², respectively. PublishedExamples.md in the sibling sadowski-special-fibers directory attributes the original examples.

## An unbounded fixed height

For each odd positive h set a=1,b=4(h²+1) and M=h². Start A₀=1,U₀=±1. Use A′=(2h²+1)A+hU and U′=4h(h²+1)A+(2h²+1)U. Write S=U+2hA and c=((h²+1)S²−1)/h². This is the preceding construction with p=2h,q=1. Modulo h² the nth iterate has Uₙ≡±1+4nh, Aₙ≡1±nh. For n≡(h−1)/2 modulo h, S²≡1 modulo h². Since S is odd, c and the regular height (S²−4h²−1)/(4h²) are integral. The neighbors are A²−1 and A′²−1; M works since 1+bM=(2h²+1)². For sufficiently large n the four heights are distinct: A/S tends in magnitude to 1/(2(√(h²+1)+h)), strictly below 1/(2h), and A′/S tends to 1/(2(√(h²+1)−h)), strictly above 1/(2h). Examples include (1,40,43121) at 9,255,1077,368448 and (1,40,81601) at 9,483,2039,697224.

## Finite searches

The commands below run each program at the displayed representative settings. The JSON receipts specify the other parameters.

```sh
node adjacent.mjs 2 1 18 131072 96
node secants.mjs 1 8 12000 22 120 131072
node fixed-one.mjs controls
node fixed-one.mjs 3 75 131072 2500000
node varying-height.mjs 256 12 36 131072
```

For the two fixed first coefficients in fixed-one.mjs, the square-root loop checks all positive x with 1+kx=y² and y≤2,500,000 for k=a,b. Each residue y²≡1 modulo k is enumerated. At each possible y, the other two factors give the necessary square condition on the product (u y²+k−u)(v y²+k−v). Modular filters precede the integer square-root test. Direct comparisons on 280 small cases gave 57 exact hits. The 281 constructed four-mark curves gave 279 with exactly four found and the two previously published five-input cases. These are counts for the stated searches. The 662,899,913 residue positions include each residue's initial slot when y≤1.
