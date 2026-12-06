# Individual Pell lifts are effectively finite, and the Dujella row admits no joint extension

Fix a rational λ=a/v>1 in lowest terms and a positive integer h with λh integral, as in JointLiftGenusThree.md. For each of the two candidate linear inputs separately, the signed Pell indices at which it passes the rational square test form an effectively computable finite set. Both the coefficient height and the index are allowed to vary between rows. On the specific Dujella row λ=3, h=1, an elementary calculation determines precisely where both square tests pass. The only resulting input pairs are (0,1) and (1,3). Neither adds two distinct positive inputs to the four-mark construction.

## The complete joint calculation for λ=3, h=1

The square tests become u²=2q−7 and v₀²=4q−7, while D²=2q²−6q+1. The Pell orbit has integral q and D on this row. Rational square roots of integral values are integral. Put t=u² and take u,v₀,D nonnegative by symmetry. Then

    v₀²=2t+7,      2D²=t²+8t+9,
    (2D)²−(uv₀)²=9t+18.

For u>3 the last identity gives 2D>uv₀+3. Indeed the equivalent positive-side comparison 3(t+1)>2uv₀ follows by squaring, with difference (t−1)(t−9)>0. At every u≥1 one also has 2D<uv₀+4. After moving terms this follows from 8uv₀>9t+2, whose squared difference is 47t²+412t−4>0. Thus an integer would have to lie strictly between 3 and 4 for every u>3. The four remaining possibilities u=0,1,2,3 give exactly (u,v₀,D,q)=(1,3,3,4),(3,5,9,8).

At q=4 the candidates are 0 and 1. At q=8 they are 1 and 3, both already present. Indeed S=13 and |D|=9 give consecutive P values 4 and 22. Their constructed inputs are 3 and 120, with 1 fixed and the regular input 19. These q values actually occur at j=0 and j=−2, respectively. This settles one of the 26 unresolved rows in JointLinearLiftSieve.md, bringing the number of original 184 rows where two distinct new marks cannot arise simultaneously to **159**. Dujella's previously published single extra input 666 on this same family is unaffected by the joint test. [Earlier constructions and attribution](PronicFamilySpectrum.md)

## An effective bound for either individual test on every fixed row

Let f be either of the two linear polynomials in JointLiftGenusThree.md and Q=4hq²−4λhq+h+1. The nonsingularity calculation there proves that fQ has three distinct geometric roots. A single lift s²=f(q) on the Pell orbit yields (sD)²=f(q)Q(q)/(h+1).

The bilateral integral recurrence starts at (S,D)=(λ,−1) and preserves vS,vD integral. Thus X=2vq=vS+a is integral. The coefficients (λ±1)h are integers and vK is integral for K=(λ²−1)h−1, so 2v f(q) is integral. For a rational square root s, it follows that 2vs is integral. Therefore Y=4v²(h+1)sD is integral and

    Y²=g(X),    g(X)=16v⁴(h+1) f(X/(2v)) Q(X/(2v)).

The denominators of these two polynomial factors divide 2v and v² respectively, so g is an integer cubic with distinct roots. If g(X)=lX³+bX²+cX+d, set

    U=9lX+3b,   V=27lY,
    A=27(3lc−b²),   B=27(2b³−9lbc+27l²d).

Then V²=U³+AU+B and 4A³+27B²≠0. Both U,V are integers. Bugeaud's Corollary 1 gives a completely explicit bound for their magnitudes from A,B. One can therefore enumerate a finite range of X and test each original square condition with exact arithmetic. This is an effective conclusion for a single lift, even when there are infinitely many unconstrained rational points on the elliptic quotient. [Y. Bugeaud, “On the size of integer solutions of elliptic equations”, Corollary 1](https://doi.org/10.1017/S0004972700031592)

This also bounds the index without any search termination assumption. With n=j+1, θ=2h+1+2√(h(h+1)), the Pell recurrence gives S=αθⁿ+βθ⁻ⁿ where α=(λ−√((h+1)/h))/2 and β=(λ+√((h+1)/h))/2. Both are positive since K>0. Thus S≥αθ^|n|, and the bound on X bounds |n|. The general elliptic bound is intended as a termination proof and may be very large. The exact joint calculation above uses only consecutive integer comparisons.

Run `node verify-effective-individual-lifts.mjs` to replay the two square gaps, all small solutions, the polynomial model transformations and the discriminant checks.
