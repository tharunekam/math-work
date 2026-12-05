# Growing gaps around all five marked inputs, including at rank jumps

Let b=12t+7, c=12t²+19t+8 and Fₜ(x)=(1+x)(1+bx)(1+cx). Suppose x and t are positive integers and Fₜ(x) is a square. For any marked abscissa H, put Δ=x−H and X=1+|Δ|. When Δ≠0, the following bounds hold uniformly.

| Mark H | Necessary bound on t |
| --- | --- |
| t | t≤max(524X,113X⁴) |
| 4t+1 | t≤max(8658X,72X⁴) |
| (16t²+20t+5)(144t³+276t²+157t+24) | t≤max(5059X,122X²) |
| (21t+13±3s)/2, for s²=33t²+46t+17 | t≤C X⁷ for an absolute constant C |

The first three assertions apply to every positive integer t. The two conjugate marks require the specified positive integral Pell parameter. The abscissa x can come from any rational point, at any rank. Thus a sixth input on a large Pell fiber must be separated from all five original marks. The fifth mark has the strongest exclusion, of order √t for the distance in original input coordinates.

## Three polynomial centers

In the three polynomial cases, expand Fₜ(H+Δ) as a polynomial in t. Its degree is 2m with m=3,3,9 respectively and leading coefficient qₘ² with qₘ=12,96,1327104. Choose the degree-m polynomial Q in t with positive leading coefficient that agrees with the positive square root through its constant term at infinity. The coefficients of Q are polynomials in Δ with fixed denominators D=8,32,2 respectively. The residual R=Fₜ(H+Δ)−Q² has degree at most m−1. Its leading coefficient for the three marks is respectively

    (3/4) Δ² (9Δ²−14Δ−16),
    (3/16) Δ (9Δ³−56Δ²+128Δ−128),
    248832 Δ²+663552 Δ.

All are nonzero at every nonzero integer Δ. Write r=4,4,2 respectively. The coefficient of tʲ in Q has degree at most m−j in Δ; that of tʲ in R has degree at most r+m−1−j. The coefficient sums and margins in the accompanying JSON give, if t exceeds the displayed maximum, all three inequalities

    Q>qₘtᵐ/2,      R≠0,      |R|<qₘtᵐ/(2D).

Here is how to reproduce the comparisons. With X=1+|Δ|, the absolute value of the leading coefficient of R is ≥cXʳ with c=27/128,45/4096,15552 respectively. For |Δ|≥128 use the highest coefficient and the triangle inequality. For 0<|Δ|<128 evaluate the polynomial as an exact rational. On t≥X, the sum of lower terms of R is at most S Xʳ tᵐ⁻¹ (X/t), where S is the sum of all absolute coefficients in those terms. The analogous bound on the lower terms of Q is S′ tᵐ (X/t). Finally |R|≤S″ Xʳ tᵐ⁻¹ with S″ the sum of all absolute coefficients in R. The supplied three margins compare these bounds directly. If Fₜ(x)=y² with y≥0 an integer, the nonzero integer Dy−DQ has absolute value at least one and Dy+DQ≥DQ. Thus |R|≥Q/D, a contradiction.

The leading coefficients also give asymptotic constants. Along any sequence with t→∞ and Δ≠0, the lower limit of |Δ|/t^(1/r) is at least (4/9)^(1/4), (32/9)^(1/4), and (16/3)^(1/2), respectively. Indeed the preceding bounds force |Δ|→∞. On any subsequence with bounded scaled offset, R has asymptotic leading term a Δʳ tᵐ⁻¹ and y+Q∼2qₘ tᵐ, with a=27/4,27/16,248832. Apply |y−Q|≥1/D. Subsequences where the ratio diverges automatically satisfy the assertion.

## The conjugate linear centers

Write w=1/t, σ=√(33+46w+17w²), and first take the plus mark. Put J=(21+13w+3σ)/2+Δw. On a fixed branch at zero,

    w³y = [(w+J)(w²+(12+7w)J)(w³+(12+19w+8w²)J)]^(1/2).

The initial square root is 12((3+√33)/2)³. Conjugation supplies a signed square root for the minus mark, which suffices for integrality. Subtract from y the rational principal part

    Σ (aᵢ t^(3−i)+bᵢ s t^(2−i)),       i=0,1,2.

For the plus branch the pairs (aᵢ,bᵢ), in ascending i, are

    (486,90),
    (2043/2+27Δ, 249/2+9Δ),
    (729+159Δ/4−9Δ²/8, 87/2+25Δ/4+3Δ²/8).

For the conjugate branch replace s by −s in this expression. After subtraction the constant term is A+B√33 on the plus branch and its conjugate on the minus branch, with

    A=351/2+123Δ/8−33Δ²/32+9Δ³/64,
    B=−Δ(5(Δ−1)²+3)/192.

In particular B≠0 for every nonzero integer Δ. These identities follow by squaring the displayed square-root series and comparing the coefficients through degree three; the exact coefficient output includes the next term as well.

Multiply the difference between y and its principal part by 192. This value is integral at every allowed integral point. The constant 192(A±B√33) is an irrational algebraic integer, with both conjugates bounded in absolute value by C₁X³. Its distance to its nearest rational integer is at least c₁/X³ by the nonzero integer norm.

For |w|≤c₂/X with a sufficiently small fixed positive c₂, both branches of J stay close to their nonzero initial values. The square root of the product above is analytic and uniformly bounded on this disk: each of its three factors stays in a fixed zero-free neighborhood of its limiting value. The normalized principal part after multiplication by w³ is also uniformly bounded there, since its degree-i coefficients in Δ multiply wⁱ. Cauchy's estimate after degree three bounds the post-constant error in y by C₃ X⁴/t for t≥2X/c₂. Therefore the error is smaller than the norm gap when t>C X⁷. This excludes integrality and proves both conjugate bounds.

The new assertions hold for arbitrarily high input and parameter. They complement the all-parameter census through 100 million. The existence of a six-input triple remains open. [Finite census](InputsThrough100Million.md) · [Earlier fixed-width search around the quintic mark](../sadowski-near/Marks.md)
