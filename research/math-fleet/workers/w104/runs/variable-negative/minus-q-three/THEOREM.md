# The negative power −q−3 in every registered half-degree

For q=2^m with m≥6, x↦x^(−q−3), fixing zero, is a permutation of GF(q²) with differential uniformity at least six. Its q-Frobenius conjugate has the same property. Permutivity follows from gcd(q+3,q−1)=gcd(4,q−1)=1 and gcd(q+3,q+1)=gcd(2,q+1)=1. For even m the norm-ratio theorem gives the stronger lower bound ten. For odd m we give a fixed trace-one curve and a degree-73 descent witness.

## A trace-one test for any fixed Frobenius numerator and odd norm denominator

Let s≥2 be a power of two, a≥1 an odd integer, and take odd m. On L=GF(q²) consider G(x)=x^s/N(x)^a with G(0)=0. Write x=t(z+ω), ω²+ω+1=0, t,z∈K=GF(q), t not 0 or 1, c=t+1, n=N(x), u=n+c=N(x+1). For output r+ω let A=r²+r+1. The coefficient of ω in the derivative is t^s(n^(−a)+u^(−a)); the real coordinate then gives z^s=r+ε+u^(−a), with ω^s=ω+ε. The norm equation n=t²(z²+z+1) raised to the s-th power supplies the second equation below.
```
E=(nu)^a+t^s(n^a+u^a)=0,
P=n^s u^(2a)+t^(2s)(A u^(2a)+1+u^a)=0.
```
Conversely, solving these two equations with tnuc≠0 suffices: recover z as the unique s-th root of r+ε+u^(−a), reverse the norm identity and evaluate the two original field powers. Each tag yields x and x+1; distinct c give disjoint pairs.

Over the affine r-line this open curve is étale. With independent coordinates c,n we have P_n=P_c=t^(2s)u^(a−1). Moving c,n simultaneously fixes u and gives E_n+E_c=n^(a−1)(u^a+t^s). The latter factor cannot vanish at a point: substituting u^a=t^s into E gives t^(2s)=0. The Jacobian determinant is therefore invertible throughout the indicated open.

Set e=max(2a,s+a), p=2s+2a+2. These bound the respective total degrees in c,n,r; every generic fibre of the étale open has at most ep sheets by Bézout. Its separable normal closure has group of order dividing (ep)!. In the triple fibre product impose pairwise distinct c_i. If this open has a point over GF(2^l) for a prime l>ep, then the unique geometric component through that point descends to GF(2): its orbit length divides l and the constant quotient of a group of order dividing (ep)!. The component dominates the parameter line by étaleness and is an absolutely irreducible curve. Its degree is bounded by δ=(ep)^3, hence its normalized genus by (δ−1)(δ−2)/2. At most 16δ branches are lost at infinity, the twelve forbidden coordinate planes for c,t,n,u and the three diagonals. None of those hyperplanes contains the component. Hasse–Weil gives a positive point count outside the deleted set for q≥δ^4 (here ep≥12). This supplies a checkable sufficient condition for every fixed pair s,a.

## Application to −q−3

Choose s=2,a=3. Then G has exponent −3q−1, and G(x)^q has the desired exponent −q−3. The even case is the norm census with h=−3, gcd(h,q−1)=3. In the odd case take e=6, p=12 and l=73. The first row of witnesses.txt uses modulus X^73+X^4+X^3+X²+1 and r=0x170134181e7483e4069. The verifier checks the three distinct nondegenerate tags on (E,P), recovers actual inputs, and evaluates the original signed exponent; its output is (r+1)+ω following conjugation. The general argument gives all odd m≥75, since δ=373,248 and 2^75≥δ^4.

The packet directly checks every odd m from 7 through 77. It contains 35 trace-one witnesses and one unrestricted six-input witness at m=7, for 216 original inputs. No interpolation identity or search heuristic is an assumption in the descent; the search program merely finds tags rechecked on the original curve and in the original quadratic field.

Run `python3 verify.py` with the sibling seven-minus-q packet present. To recreate discovery, run `python3 eliminate.py`, compile search.cpp with `g++ -O3 -std=c++17 -mpclmul`, and use inputs.txt on standard input. The elementary 15-term reduced eliminant and both expanded equations are included. The universal geometric argument has not been represented in Lean.
