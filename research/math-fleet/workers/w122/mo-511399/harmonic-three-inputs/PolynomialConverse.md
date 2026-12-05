# Polynomial coefficient families with three fixed positive marks

Let a be a fixed positive integer and f a rational polynomial. Suppose there are infinitely many positive integers b for which f(b) is a positive integer, the coefficients a,b,f(b) are pairwise different, and the product (1+ax)(1+bx)(1+f(b)x) is a square at three distinct fixed positive integral x. Then f has degree three and is affine-conjugate over Q to the cubic Chebyshev polynomial 4X³−3X. The reciprocals of the three fixed inputs form an arithmetic progression. Four distinct fixed positive integer inputs are impossible. This is a restriction on polynomial coefficient families with fixed heights. It does not bound the moving positive marks on a fiber.

## Simultaneous square covers

Write r_i=−1/x_i and let P_i consist of the finite preimages of r_i by f of odd multiplicity, considered over an algebraic closure. Distinct P_i are disjoint. For nonconstant f the odd finite branch support of (1+ax_i)(1+bx_i)(1+f(b)x_i), as a polynomial in b, is S_i={r_i} △ P_i. Let B be the union of the S_i. The normalization of one geometric component of the joint square-root cover is a multiquadratic cover of the b-line. Factors differing by nonzero constants yield the same geometric quadratic extension. Its ramification index is two at each branch point in characteristic zero.

One component has infinitely many S-integral lifts over a common number field. Indeed the b and square-root coordinates on the original cover are integers, and normalization adds functions integral over this finite affine cover after clearing finitely many fixed denominators. Singular and branch fibers form a finite exceptional set. Siegel's theorem gives genus zero and at most two geometric points above infinity. If infinity is unramified, the covering degree is at most two. If it is ramified, the degree is at most four. Riemann–Hurwitz gives zero, two, or three total branch points for covering degrees one, two, or four respectively. The degree-four case requires ramification at infinity. Hence |B|≤2 in every case.

Write d=deg f and k for the number of fixed inputs. Every member of P_i either equals r_i or belongs to B. Disjointness of the P_i gives Σ_i |P_i|≤k+2. In the fiber over each r_i the ramification of f is at least (d−|P_i|)/2, since an even multiplicity m uses at least m/2 ramification and an odd m at least (m−1)/2. A degree-d polynomial has total finite ramification d−1. Consequently (k−2)(d−1)≤2.

## Degrees at most two

The constant case has three different finite branch points from the independent linear polynomials, contradicting |B|≤2. For linear f, a fixed r_i contributes no finite branch points, while a nonfixed r_i contributes the two-point set {r_i,f⁻¹(r_i)}. The identity gives repeated coefficients. Every other linear f fixes at most one r_i, so the two remaining supports must coincide and f swaps those two distinct real points. This contradicts its positive slope, which follows from f(b)>0 for unbounded b.

For quadratic f and k≥3, the unique finite critical value r_C must occur among the marked values: if it did not, 2k≤k+2. Its fiber has no odd preimage and the other k−1 fibers each have two. Thus 2(k−1)≤k−1+2, forcing k=3. Equality shows the two unramified values are fixed, and each has another preimage in B. As r_C belongs to B, f(r_C) is one of those fixed values. Conjugate f by its orientation-preserving real affine map to Z²+C. Its critical orbit 0→C→C²+C must land at a fixed point on the second step. Then (C²+C)²=C², giving C=0 or −2. The first repeats the critical value and the fixed target. In the second case the three marked values, in increasing order, correspond to −2,−1,2.

Put the three positive inputs in order u<v<w. Matching affine coordinates yields u=3vw/(4w−v) and

    (w−v)f(b)=3vw b²+2(2w+v)b+3.

Here d₀=gcd(v,w) divides 3. Put V=v/d₀ and W=w/d₀. Integrality of u implies 4W−V divides 12d₀, because gcd(4W−V,W)=1 and gcd(4W−V,V) divides 4. Thus 3W<4W−V≤12d₀, so W<4d₀≤12. Enumerating d₀=1,3 and 1≤V<W<4d₀ with gcd(V,W)=1 gives only (u,v,w)=(5,6,15),(22,24,33). Both have w−v=9 and the right hand side is always 3 modulo 9. Neither admits integral f(b).

## The cubic case

For d=3 and k=3 all inequalities above are equalities. Every marked value is itself an odd preimage in its own fiber. The two other odd preimages both occur in the unique unramified marked fiber. Indeed each cubic fiber has either one or three odd preimages, and their sum must be five. In both remaining fibers the other preimage is double: a triple preimage would contribute two ramification units while the equality requires one. Thus the two critical values are distinct and fixed. Conjugate them to −1,1. In these coordinates the cubic is g(X)=X+(X²−1)(lX+m). The discriminants of (g(X)−1)/(X−1) and (g(X)+1)/(X+1) vanish, yielding (l−m)²=(l+m)²=4l. Thus m=0,l=4, and g(X)=4X³−3X. Its remaining fixed point is zero. The three original r_i are in arithmetic progression.

No d≥4 can preserve three fixed inputs. The same inequality rules out k≥4 in degree three, and the lower degrees were excluded above. The explicit family in ChebyshevConstructions.md realizes the cubic obstruction with a further moving integral mark. Dujella's MathOverflow question and the earlier constructions are at https://mathoverflow.net/questions/511399 .