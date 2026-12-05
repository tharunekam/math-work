# Common inputs of curves with square-related coefficients

Fix positive a,b and two different third coefficients c₁,c₂ in the same rational square class. If the two original cubics share at least two positive integral inputs, the larger coefficient is an integer-square multiple of the smaller one. For c₂=c₁h² with 2≤h≤10³⁷ the two cubics share at most two positive inputs of any height. The sharp family in TwinPellFamilies.md realizes two.

## Gcd closure

Write g=gcd(c₁,c₂) and cᵢ=g pᵢ², so gcd(p₁,p₂)=1. A common mark x supplies positive solutions C=p₁ and C=p₂ to sU²−gx C²=1, where s is the squarefree kernel of (1+ax)(1+bx). For D=gx let w=√s U₀+√D C₀ be the solution with minimal positive C₀. For any solution v=√s U+√D C, multiplying v by w² or w⁻² preserves the lattice √s ℤ+√D ℤ and the defining equation. More explicitly w²=sU₀²+D C₀²+2U₀C₀√(sD), with the minus sign for its inverse. The maps preserve the inverse √s U−√D C as well.

Reduce v by powers of w² to [w⁻¹,w). The new value has |C|<C₀ in the interior, so it must have C=0 or contradict minimality. A solution with C=0 is possible exactly when s=1, and then its positive value is 1. The lower endpoint is w⁻¹. Consequently all positive v are odd powers of w when s>1 and integral powers of w when s=1. For odd powers the coefficient of √D is an odd integral multiple of C₀ by the odd binomial expansion. For s=1 the same coefficient for every positive power is an integral multiple of C₀. Thus C₀ divides both coprime pᵢ and must be 1. The coefficient g itself retains x.

If g differs from both cᵢ, two common marks would provide three square-class completions g,c₁,c₂, contradicting SquareClassCompletions.md. This proves the claimed divisibility. It also shows that if c₂=c₁ h², any eligible x gives y=c₁x with (1+y)(1+h²y) square.

## Exact parametrization of all common inputs

Let s be the squarefree kernel of 1+y. The equation sU²−yC²=1 contains C=1, so its least positive solution is w=√(y+1)+√y. By the preceding reduction, h occurs if and only if h=U_(k−1)(√(y+1)) for some k≥2, with k odd whenever s>1. Here U denotes the Chebyshev polynomial of the second kind. If s=1, y+1=u² for u≥2, and the parity recurrence gives h odd exactly when k is odd. Thus for odd h all representations are h=F_j(P), P=y+1≥2 and j≥1, with F_0=1, F_1=4P−1, F_(j+1)=(4P−2)F_j−F_(j−1). For even h all representations are h=U_j(u), u≥2 and j odd, with y=u²−1. These characterizations work in both directions. The actual x is recovered by checking divisibility by c₁.

For an independent finite determination at any given h, write 1+y=rP² and 1+h²y=rQ² with r squarefree. Then r(hP−Q)(hP+Q)=h²−1. In each prime power exactly dividing the right side, allocate zero or one exponent to r and distribute the rest between the two remaining factors. Requiring their sum divisible by 2h and their difference even recovers all positive y. The code twin_shared_inputs.py matches their ratio modulo h before testing the full conditions. This was checked against the recurrence parametrization separately for every 2≤h≤5000.

## Exhaustive coefficient range

The recurrence F_j(P) is congruent to (−1)^j modulo 4. When h≡3 modulo 4 the odd degree j=1 already gives its unique base. A third representation requires some j≥5. For even h the odd-degree Chebyshev representation j=1 also exists whenever any representation of higher degree exists. Its third representation likewise requires some j≥5. When h≡1 modulo 4 only even degrees occur, so a third representation requires a degree at least six. At any fixed degree the polynomial is strictly increasing for the applicable bases P,u≥2, as is its value in the degree. Both assertions also follow directly from the hyperbolic sine formula.

The C++ program visits all eligible higher degrees and bases until their values exceed the bound. It stores all representations of degrees seven and greater in the two odd-degree cases, then checks every quintic candidate for cubic or higher collisions. It separately checks every remaining higher representation for a cubic collision. In the even-degree case it visits degrees six and greater and checks every candidate for quadratic and quartic representations. Every recurrence value, bracketing inequality, and equality is computed with exact unsigned 128-bit integer arithmetic. A floating estimate selects the initial base for a bracketing search. Before multiplication the program compares against the exact limit to prevent overflow.

At bounds 10³⁶ and 10³⁷ the program produced no h with three representations. Accordingly any distinct pair with quotient h² and h≤10³⁷ retains at most two common positive inputs for every fixed a,b,c₁. The bounds on h are computational. The divisibility and parametrization above hold with no bounds.

```sh
c++ -O3 -std=c++20 chebyshev_shared.cpp -o chebyshev-shared
./chebyshev-shared 37
```

## Counts on one original cubic

For distinct fixed coefficients a,b,c, put Δ=|(a−b)(a−c)(b−c)| and G=gcd(|a−b|,|b−c|). The number of positive marked inputs in any prescribed square class x=fX² is at most 2^(1+ω(Δ)+ω(G)), where ω counts distinct prime factors. A prime appearing in the squarefree parts of 1+ax,1+bx,1+cx must appear in exactly two of them, and it divides the associated coefficient difference. A prime dividing only one difference has at most two possible assignments including absence. A prime dividing all three has at most four. For fixed assignments, any two of the three corresponding equations have the form sU²−afX²=1 and tV²−bfX²=1. The simultaneous Pell argument of SquareClassCompletions.md gives at most two X. Primes dividing f cannot appear. For consecutive coefficients only the prime 2 can occur and it has at most two assignments, so the bound is four. When the first and third coefficients are even, all squarefree parts are trivial and the bound is two.
