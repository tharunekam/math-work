# Every section with branched finite numerator descends to Q(c)

Maintain the notation and nondegenerate Pell hypotheses of TwoMarkedDescent.md and LaurentUnits.md. For every positive section with infinitely many integral specializations, all the following statements hold without any bound on the four input integers or on pole order.

1. If at least one of 1+ax and 1+bx has any odd finite zero on the product conic, then x belongs to Q(c).
2. In the remaining case of two even finite numerator divisors, either x belongs to Q(c), or its pole order is one and it gives a symmetric integer pair as in LaurentUnits.md.

Thus every genuinely new section on a two-mark family either belongs to Q[c], with positive leading coefficient and odd degree at most eleven, or is one of the symmetric-pair order-one possibilities. This conclusion does not exclude exceptional integral inputs on individual fibers.

## A unit on the cover with four points over infinity

Write K=Q(c,s), s²=d(1+uc)(1+vc). The original theorem gives x and the square root of (1+ax)(1+bx)(1+cx) in K. Work temporarily over algebraically closed constants. The only poles of nonconstant x are the two conjugate poles of c, both with the same order h. The original square identity gives h odd.

The odd finite zeros of 1+ax, if any, must occur at c=a. There are exactly two points of this fiber, both unramified. The zero divisor has total degree 2h, so both points then occur with odd multiplicity. In this case 1+ax has squareclass c−a: the quotient has even divisor on the genus-zero product conic. If there is no odd finite zero, 1+ax has squareclass 1+uc instead, because 1+uc has two simple poles and its sole zero has order two. The same argument applies to 1+bx using c−b or 1+uc.

When at least one finite numerator branches, the product has the class of a quadratic D(c). If both branch, take D=(c−a)(c−b). If only the a-numerator branches, take D=(c−a)(1+uc); interchange a and b in the last expression when appropriate. In each case adjoin z satisfying z²=D(c). This gives a biquadratic cover of the c-line: the class of D remains nonsquare on the product conic since it has simple zeros above a positive, unramified c value. Both radicands have degree two; their leading coefficients are nonzero constants. Thus precisely four unramified points lie over infinity after extension of constants. The involutions τ negating z and σ negating s commute; each exchanges the appropriate pair of sheets.

Set x₀=−(a+b)/(2ab) and j=(b−a)/(4ab). The square root R of (x−x₀)²−4j² exists on this cover, since its square is (1+ax)(1+bx)/(ab), and τR=−R. Put f=x−x₀+R. Then f·τf=4j² and f+τf=2(x−x₀). Both f and its inverse are integral over the coordinate ring away from the four infinities: f satisfies a monic quadratic with regular trace and nonzero constant norm. Hence its divisor is supported at those four points only.

Above each pole of x the involution τ exchanges two points. The valuations of f there are opposite by its norm and have absolute value h by its trace. The involution σ exchanges the two such pairs and commutes with τ. The only two possible signs for the first valuation in the second pair show that σ div(f)=div(f) or σ div(f)=−div(f). In the first case σf=λf and in the second σf=λτf for a scalar λ. Applying the τ norm gives λ²=1. Taking traces now gives

    σ(x−x₀)=±(x−x₀).

On the two real sheets above all sufficiently large positive c, both corresponding x values diverge, since both are poles. Each is necessarily positive there: all three factors of the original square would be negative if x were sufficiently negative. Their sum cannot be the constant 2x₀. The plus sign follows and x belongs to the σ-fixed field. Descending the constants gives x in Q(c), as claimed. As it has no finite poles, it is a polynomial.

For the other case LaurentUnits.md proves the h≥3 and h=1 assertions. Finally PoleBounds.md bounds the pole order by twelve and the original identity forces it odd, giving degree at most eleven. For every polynomial x not on the original square surface the remaining detection problem is the single square-twist identity

    (1+ax)(1+bx)(1+cx) = d (1+uc)(1+vc) y(c)².

The earlier polynomial_pade.py bounds and solves this exact polynomial problem for each given parameter row.
