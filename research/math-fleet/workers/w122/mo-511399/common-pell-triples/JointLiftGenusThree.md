# A genus-three curve for two simultaneous square lifts

Fix a positive integer h and a rational λ>1 with λh integral. These conditions include every rational coefficient row of the three-parameter construction, where λ=u/v in lowest terms and h=v²d₀. The smooth projective curve parametrizing the simultaneous square tests for the two linear lifts has genus **three**. In particular there are only finitely many rational parameter values on each fixed row, even before restricting to integral Pell-index values. The all-index certificate in JointLinearLiftSieve.md gives effective exclusions on 158 particular rows.

Set μ=λ²−1, K=μh−1 and q=(S+λ)/2, with D=(Pⱼ₊₁−Pⱼ)/2 as in the joint sieve. The initial pair (S,D)=(λ,−1) and the determinant-one recurrence imply

    (h+1)D²−hS²=−K.

The curve is the simultaneous square-root cover of the q-line defined by

    u²=f₊=(λ−1)hq−K,
    v²=f₋=(λ+1)hq−K,
    D²=Q/(h+1),     Q=4hq²−4λhq+h+1.

Here u² and v² correspond to 1+μh x₊ and 1+μh x₋. Thus every Pell-index instance in which both lifts are rational squares maps to a rational point of this curve.

## The branch divisors

The two linear roots are r₊=λ+1−1/((λ−1)h) and r₋=λ−1−1/((λ+1)h). Since (λ−1)h is a positive integer, K>0, these roots are distinct, and r₊≥λ. The quadratic has two distinct geometric roots because its discriminant is 16hK. Also Q(r₊)>0.

For the remaining collision put x=(λ+1)h, a positive integer. Exact expansion gives

    x² Q(r₋)=h(3x+2)²−x²(4x+3).

A zero would give (3x+2)² dividing x²(4x+3). But gcd(3x+2,4x+3)=1 because 3(4x+3)−4(3x+2)=1. It would follow that (3x+2)² divides x², impossible for positive x. This divisibility also covers rational λ arbitrarily close to 1.

Each of the three defining functions has its own simple finite zero over the algebraic closure. Their square classes are therefore independent. The cover is geometrically connected and has degree eight. It branches at the two linear roots, the two quadratic roots and infinity, with ramification index two over each point. At infinity the two linear functions have odd order, and their ratio and the quadratic have even order and square leading unit over the algebraic closure; the local ramification index is still two. Riemann–Hurwitz gives 2g−2=−16+5·4=4. [Riemann–Hurwitz formula](https://stacks.math.columbia.edu/tag/0C1B)

Faltings' theorem gives finiteness over the rationals. A fixed (S,D) occurs at most once on the bilateral orbit: the real multiplier 2h+1+2√(h(h+1)) exceeds one and the norm −K is nonzero. The theorem therefore gives finiteness of all simultaneous signed-index lifts on every such row. It supplies no explicit maximum index. [Faltings’ theorem, Theorem 2.1](https://www.math.mcgill.ca/darmon/pub/Articles/Expository/12.Clay/paper.pdf#page=15)

## Three elliptic quotients

The three quotient curves y²=f₊Q/(h+1), y²=f₋Q/(h+1), and y²=f₊f₋Q/(h+1) are smooth curves of genus one. Each has a rational point at a linear root. Their pullbacks of dq/y transform by three distinct characters of the three sign changes (u,v,D). They are therefore independent and span the three-dimensional space of regular differentials. The product of the three quotient maps induces an isogeny from the genus-three Jacobian to the product of the three elliptic curves over the rationals. These quotients specify three concrete curves on which to test the remaining parameter rows.

The arithmetic replay verifies the resultant identity and absence of collisions at 180,320 rational parameter pairs and the three equations at 10,450 orbit positions. The argument above covers every stated parameter. Run `node verify-joint-lift-genus.mjs`.
