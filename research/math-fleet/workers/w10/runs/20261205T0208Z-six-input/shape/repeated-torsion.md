# Repeated torsion triples and the calibration curve

For the cubic and sign relation of three-positive-torsion.md, allow repeated input values. If two copies of the same signed abscissa occur with opposite ordinates, they cancel, forcing the remaining positive point to be a two-torsion root, which is impossible. Thus the remaining case has two equal signed points at x, and a point at z with P_z=±2Pₓ+T. Only the largest-coefficient torsion can occur, by the same real-component argument. The U-coordinate of 2P in the shifted monic model is (U²−t)²/[4U(U+b)(U+c)], either by the tangent formula or the limit of the secant identity. Therefore

    z+δ=4t (x+δ)(x+1/B)(x+1/C)/[(x+δ)²−t]².

This gives the decreasing upper bound 4τ(1+1/(Bx))(1+1/(Cx))/[x(1−τ/x²)²], τ=1/(BC), as in the distinct case. The substitutions (B,C,x)=(3,4,1),(2,5,1),(1,11,1),(1,2,4) give, respectively, 80/121,8/9,24/25,720/961, all strictly below one. Consequently B=1 with C≤10 or B=2 with C≤4, and x≤3.

Clearing the tangent identity yields

    (zA+1)[(BCx²−1)A+2BCx+B+C]²
        −4(A−B)(A−C)(Ax+1)(Bx+1)(Cx+1)=0.

Its constant coefficient in A is (B−C)². Therefore A divides (B−C)². There are exactly 15 possible sorted coefficient triples and 45 endpoint tests. The only positive integral output is B=1,C=4,A=9,x=z=1. On this model P=(1,10) has 2P=(0,1) and 3P=(−1/9,0), so it gives the claimed calibration.

## All rational points of the calibration

The change X=36x+36,Y=36y gives Y²=X(X−27)(X−32). For a rational point away from the three roots, let d₀,d₁,d₂ be the signed squarefree classes of X,X−27,X−32. Their product is a square. Negative valuations of X are even by the monic cubic equation, and a prime not dividing either difference of an individual root to the other two cannot occur in its class: if the factor has positive valuation, the other two are units. Real signs and the three root differences give the initial lists

    d₀∈{1,2,3,6}, d₁∈{±1,±3,±5,±15}, d₂∈{±1,±2,±5,±10}.

The square product condition leaves 16 possibilities. With rational denominators cleared, some primitive integer quadruple u,v,w,h satisfies d₀u²−d₁v²=27h² and d₀u²−d₂w²=32h². Enumeration modulo 64 requiring at least one odd variable leaves only (1,1,1),(2,5,10),(3,−15,−5),(6,−3,−2). These are precisely the classes of the identity and the three rational roots. For a root e, the specialized class of its vanishing entry is (e−f)(e−g), f,g the other two roots.

For clarity, these four classes give a rank bound by elementary full two-descent. Translation by (e,0) multiplies the three classes by its own classes. This follows from X′−e=(e−f)(e−g)/(X−e) and X′−f=(e−f)(X−g)/(X−e), since the product of all three classes of X−eᵢ is trivial. Translating by a matching torsion point makes all three entries squares. Such a non-root point (X,Y) has a rational half: choose rational rᵢ with rᵢ²=X−eᵢ and r₁r₂r₃=−Y. Let h=r₁r₂+r₁r₃+r₂r₃. The point (X+h,−Y−(r₁+r₂+r₃)h) doubles to (X,Y) by the tangent formula. Thus E(Q)/2E(Q) has at most four elements. By Mordell's finite-generation theorem and |E(Q)[2]|=4, its rank is zero.

Both good reductions at 7 and 11 have 12 points. The prime-to-p torsion injects at good reduction, so the total rational torsion order divides 12. The point (72,360) has order 6, with triple (32,0), and (0,0) is independent two-torsion. These twelve points exhaust E(Q). In the original x-coordinate their finite abscissas are −1,−2/3,−1/3,−1/4,−1/9,0,1. The sole positive integral input is 1.

This point group was already catalogued. The further change X=4u+20,Y=8v+4u+4 gives the minimal curve [1,0,1,−19,26], LMFDB 30.a6 (Cremona 30a2). Its rank and torsion agree with the independent descent. The group theorems invoked above are standard, for instance in J. S. Milne, Elliptic Curves, Chapters II and IV.

Sources: https://www.lmfdb.org/EllipticCurve/Q/30/a/6, https://www.jmilne.org/math/Books/ectext6.pdf.
