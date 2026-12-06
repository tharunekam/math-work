# An elementary global height lower bound for split elliptic curves

Let E be Y²=X(X−p)(X−q), with integers 0<p<q. Divide p,q by the largest square dividing their gcd, using the rational change of variables (X,Y)=(u²X′,u³Y′). Use p,q for the new roots and put s=gcd(p,q), which is squarefree. For every rational nontorsion P the following explicit inequality holds:

    exp(24 ĥ(P)) ≥ κ q(q−p)² / ∏ℓ ℓ^{wℓ}.

Here ĥ(P) is one half the limiting logarithmic x-height. The finite product ranges over the primes of 2pq(q−p). Set κ=64 if 2|s, or if s is odd and the unique even root difference has 2-adic valuation one. Otherwise κ=1.

Each ℓ|s has weight zero. At ℓ∤s dividing a root difference, exactly one pair of roots collides. Translate a member of that pair to zero so the equation becomes y²=x(x−u)(x−v), where m=vℓ(u)≥1 and v is a unit. For odd ℓ with −v a quadratic nonresidue the weight is zero. For the other odd primes it is 3m/2 when m is even, and 3(m²−1)/(2m) when m is odd. The dyadic weight for 2∤s is the explicit finite-state value below. All weights are nonnegative rationals. No assertion of optimality is needed.

| Roots p,q | Certified lower bound for exp(24 ĥ(P)) |
|---|---:|
| 466830,480260 | 5543810999936000/81 |
| 53,104 | 270504 |
| 2231,2304 | 5329/48 |
| 14904,15125 | 48841/40095 |
| 104,125 | 441/5 |

## Real term and normalization

For a reduced rational abscissa n/d, duplication uses F=(n²−pq d²)² and G=4nd(n−pd)(n−qd). The gcd of these two homogeneous polynomials at a primitive pair involves only primes of 2pq(q−p), as follows directly by reducing modulo any other prime. A translation by an integral branch point replaces n by n−ed and the output numerator by F−eG while preserving G, so it preserves the gcd and may be performed independently at each prime.

All nontorsion doubles R=2P are on the unbounded real identity component, with X>q. Therefore F≥n⁴(1−p/q)². The raw numerator n is at least q, or 4q when R has even denominator (on an integral monic cubic every x-denominator is a square). Put εℓ(R)=vℓ(gcd(F,G)), μℓ(R)=Σ_{j≥0} εℓ(2ʲR)/4^{j+1}. Telescoping h(x(2R))≥4h(x(R))+2log(1−p/q)−Σ εℓ(R)log ℓ and using ĥ(2P)=4ĥ(P) gives precisely the stated bound if 3μℓ(R)≤wℓ. This reasoning only uses the nontorsion case, so all finite duplication coordinates exist. It also retains the term h(x(R)) when an explicit numerator ceiling is preferable.

## Primes shared by all branch differences

For ℓ|s the minimum gap valuation is one. If all three valuations are one, write u=ℓu₁ and v=ℓv₁, with distinct nonzero residues u₁,v₁. For a singular input x=ℓz, the even valuation of y² forces z modulo ℓ to be among 0,u₁,v₁. In each case z²−u₁v₁ is a unit. Thus vℓ(F)=4 and vℓ(G)≥4. These computations can be made on ℓ-integral x, since its reduced denominator is then a unit.

If the closest pair has gap valuation m>1, take vℓ(u)=m and vℓ(v)=1. For t=vℓ(x)=1 the first two linear factors have valuation one, hence the third must have even valuation at least two and vℓ(G)≥4, while vℓ(F)=4. No integer 1<t<m is possible, since the square ordinate would then have odd valuation 2t+1. For t=m, vℓ(x−u) must be at least m+1. For t>m its valuation is m. Both cases give vℓ(G)≥2m+2=vℓ(F). The extra valuation of the constant 4 in G supplies at least two more at ℓ=2. Unit and negative-valuation inputs have unit homogeneous F and retain a unit numerator. Hence every double has a unit reduced numerator in the translated coordinate, all further duplications have gcd prime to ℓ, and at 2 every double has denominator divisible by four.

## One colliding pair

Use the capped state t=min(m,max(0,vℓ(x))). At odd ℓ all duplications have loss ε=2t and next state 2min(t,m−t). Indeed, for 0<t<m the denominator valuation is 2t. If 2t≠m, the numerator valuation is 2min(2t,m). At 2t=m the numerator valuation is at least 2m, giving capped next state m. At t≥m the numerator valuation is 2m and G has valuation at least 2m. Unit or negative inputs stay at zero state. If −v is a nonresidue, the square ordinate rules out every interior t because its unit part is −v times a square modulo ℓ. Consequently all doubles have state zero in the nonsplit case.

The exact discounted loss is μ(t)=t−t²/(2m): substituting the next state gives 4μ(t)−μ(next)=2t. At a double the state is even, hence its maximum attainable cap is bounded by m when m is even and m−1 when odd. This proves the odd weights. For a simpler entirely integral bound one may use 2m if m is even and 2(m−1) if m is odd, also allowing this bound at nonsplit primes.

At 2 with odd s the state table has the following rows.

| Current state | Loss | Next state |
|---|---:|---:|
| 0 | 0 | 0 |
| m | 2m | 0 |
| 0<t<m and 2t=m | m+2 | m |
| Other interior t | min(f,g) | min(m,max(0,f−g)) |

In the last row f=2min(2t,m), g=2+2t. At the exceptional interior row the odd units of equal valuation in the numerator differ by an even number, giving actual numerator valuation at least 2m+2. Thus all rows follow directly from the integral duplication formula. For each t, iterate until the first repeated state and sum the geometric cycle exactly to obtain μ(t). The dyadic weight is three times the maximum over states in the image of the transition map, since the initial point is a double. If m=1, the actual doubled x-valuation is negative even at state zero, yielding the extra factor 64. If m=3 every double reaches state zero, so the weight is zero. A convenient coarser integral bound is 2m for m even, 2m−4 for odd m≥5 and zero for m=1,3.

The accompanying verifier checks 59874 independent valuation transitions (3324 at 2) by direct homogeneous numerators and denominators. On 1938 normalized small equations, it also checks the simpler integral duplication-gcd bound along 10803 doubles starting from 3637 actual rational points. The five sample inequalities above are exact rational outputs. Run `node verify.mjs` next to `receipt.json`.

## Good-reduction denominator factor

For an even positive k, the same proof with R=kP bounds 6k² ĥ(P) below by the logarithm of the right-hand side in the theorem. For each odd prime of good reduction whose finite group exponent divides k, kP belongs to the kernel of reduction. Its reduced x-denominator is divisible by ℓ². These primes are disjoint from the discriminant factors. If L is their product, the right-hand side can therefore be multiplied by L⁶. This also works with any subset of the qualifying primes.

For (14904,15125) take k=12. At 7, 41 and 73 the orders are 12, 48 and 72, and the exponents are 6, 12 and 12. The resulting lower bound is log((48841/40095)(7·41·73)⁶)/864, exceeding 1/16. The accompanying code enumerates the finite groups, tests the exact exponents and certifies the last comparison using e<68/25.
