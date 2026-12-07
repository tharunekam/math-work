# Four positive inputs with unbounded prescribed squares at fixed coefficients 1 and 2

For infinitely many positive integers L, every one of them a square, infinitely many odd integers c give at least four distinct positive inputs on y²=(1+x)(1+2x)(1+cx), one of which is L. The coefficient pair (1,2) stays fixed throughout both infinite choices.

Take z+s√2=(3+2√2)^(2j+1) for any integer j≥0. Then z²−2s²=1, gcd(z,s)=1 and s≡2 mod 4. The latter follows because (3+2√2)²≡1 mod 4. The positive integers s increase without bound. Put

    L=s²,   m=(z+s)/(z−s),   k=2(z+s)/s=4m/(m−1).
    
Starting at (v,w)=(z,z+2s), iterate

    v′=z²v+2s(z−s)w,     w′=2s(z+s)v+z²w.

Call the initial pair index n=0. All coordinates are odd and strictly increase. The matrix has determinant z⁴−4s²(s²+1)=1 and preserves (z−s)w²−(z+s)v²=2s. The initial equality follows from (z+s)²=m(s²+1), z²+1=2(s²+1), (z+2s)²+1=2(z+s)². At every index define

    h=(v²−1)/2,   H=(w²−1)/2=m(h+1)−1,
    M=(z+s)v²+s=(z−s)w²−s,   c=(M²−1)/s²−1.

The exact congruence selecting an odd integral c is s/2 dividing 2n+1. Indeed w≡z mod s and v≡z+2ns mod 2s² by the recurrence. Then v²≡1+4nsz and M≡z+(4n+2)s mod 2s². Consequently M²−1≡4(2n+1)sz mod 2s², which is divisible by 2s² exactly as asserted. Since s/2 is odd, this selects infinitely many n for each s.

At any accepted index the four candidate inputs are

    L,    h,    H,    (c−3)/2.

To verify them, expand c=k²h²+(k²+2k)h+2k+1. Direct multiplication using m(k−4)=k yields 1+ch=(1+h)(kh+1)² and 1+cH=(1+H)(kh+3)². The remaining factors at these two inputs are the squares 1+2h=v² and 1+2H=w². At L use 1+2L=z² and

    1+cL=M²−s²=(z+s)(z−s)v²w²=(1+L)v²w².

Finally 1+cx=(1+x)(1+2x) at x=(c−3)/2. All four target products are integer rational squares, hence integer squares. For large accepted n one has L<h<H<(c−3)/2 by quadratic growth in h. As c increases, the resulting models are distinct.

## Which prescribed constants occur in this construction?

Suppose one imposes the same polynomial identity 1+cL=(1+L)(1+2h)(1+2H), with m,k rational and m(k−4)=k, k>4. Comparing leading coefficients gives L(k²−4m)=4m. Thus L=4/(k²−4k−4), or (k−2)²=4(2L+1)/L. If L is a positive integer, L(2L+1) is a square, and coprimality forces L=s², 2L+1=z². Conversely these Pell data give k=2+2z/s and m=(z+s)/(z−s) and the displayed identity. The condition on the 2-adic valuation of s above ensures a supply of odd integral coefficients on the chosen recurrence orbit.

## All recurring rational polynomials of degree at most two

For every one of the fixed values of s above, the only polynomials X(h)∈Q[h] of degree at most two that give positive integral inputs at infinitely many accepted indices are exactly L, h, H and (c−3)/2. This conclusion assumes only an integer square at the specified indices.

Write V=1+2h, W=1+2H. The smooth conic w²−mv²=m−1 with v²=V and w²=W maps with degree four to the h-line. Its finite branch values are the distinct zeros of V and W. For f(h)=(1+X)(1+2X)(1+cX), an odd-order zero outside these two values gives four distinct odd-order zeros on the conic over the algebraic closure. The connected double cover Y²=f over the conic then has genus at least one by Riemann–Hurwitz. By Siegel's integral-point theorem it cannot contain infinitely many points with integral v,w,Y. One can remove the finitely many exceptional singular points and pass to the normalization: for rational h-polynomials all coordinate denominators outside a fixed finite set of primes remain integral on the normalization, by integral dependence. Thus all finite odd-order zeros of f must be among those two branch values. This is only a necessary condition and suffices below.

Both branch values have c-value C₀=−1/L since 1+Lc=(1+L)VW. The quadratic c has critical value C₁=k−k²/4=−1−1/L. The two roots of c−1 are −1 and −2/k. The polynomial c−2 is irreducible over Q: its discriminant is k²(k²−4k+8)=4k²(3s²+1)/s², and 3s²+1≡13 mod 16.

* For a constant t>0, which must be integral, the common factor (1+t)(1+2t) does not change zero orders. The quadratic 1+ct can have a double zero only for t=−1/C₁=L/(L+1), which is not integral. Otherwise both its zeros must be the conic branch values, forcing t=L.
* Let X be linear with positive slope. Its rational zero of 1+2X cannot cancel against 1+cX, because that would give c=2 at a rational argument. Thus this is one odd-order zero. The degree of f is five, so it is the only odd-order zero. The zero of 1+X must cancel against 1+cX, forcing c=1 there. Write 1+X=u(h+1) or u(h+2/k), with u>0. The quadratic Q=(1+cX)/(1+X)=c+(1−c)/(1+X) must have a double zero because f=(1+2X)(1+X)²Q. For the first choice the discriminant of Q vanishes exactly at u=1 or u=m, giving h or H. For the second it vanishes exactly at u=−1 or u=−m. Both are excluded by the slope.
* Let X be quadratic with positive leading coefficient. If 1+2X had a double zero, it would be nonnegative everywhere on the real line. The polynomial 1+X would have two simple nonreal zeros. Neither can be a conic branch value or a root of c−1, contradiction. Thus 1+2X has two simple zeros. If it shares a zero with c−2, it is proportional to that irreducible quadratic. Otherwise neither zero can cancel against 1+cX, and the two zeros must therefore be the conic branch values. In that case 1+2X is proportional to VW, hence to 1+Lc. In both cases X=αc+β with α>0 rational.

For the last case use T=c as an independent variable and write x=αT+β. Any odd zero of F(T)=(1+x)(1+2x)(1+Tx) must lie at C₀ or C₁: other T-values have two simple h-preimages away from both conic branch values. Put u<v for the zeros of 1+x and 1+2x, respectively, so v−u=1/(2α). If F has no odd zeros, cancellation requires u=1 and v=2, giving x=(T−3)/2. If F has odd zeros, degree four forces both C₁ and C₀ to occur. A linear-factor zero outside this pair forces u=1 or v=2, respectively, by cancellation. If both u and v lie in the pair, u=C₁ and v=C₀ give 1+Tx=1+(T²+(−1+1/L)T)/2, whose two distinct nonreal zeros contradict the restriction. If only v lies in the pair, u=1 contradicts u<v<0. If only u lies in the pair, v=2 and 1+Tx has a second simple zero 1/(2α)=2−u>2, again impossible. If neither lies there, one recovers u=1, v=2 and the square case. This finishes the classification. [An earlier arithmetic use of the conic and integral-point argument](../fixed-one-two-pell-pencil/FourRecurringFibonacciPellInputs.md)

## Exact examples

The specialization s=2, z=3, n=1 gives c=57206531 and inputs 4,1512,7564,28603264. This lies in the previous fixed-square-4 Fibonacci–Pell pencil. With s=70, z=99, n=17, the prescribed input is 4900 and c has 301 digits. The JSON certificate records both coefficients, all eight inputs and their positive square roots in full. Run `node verify-square-inputs.mjs` for an exact-integer replay. [Examples](square-examples.json) · [The fixed-square-4 classification](../fixed-one-two-pell-pencil/FourRecurringFibonacciPellInputs.md)
