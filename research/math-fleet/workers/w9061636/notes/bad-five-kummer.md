# Type B at 5 for the registered residue class

Fix a signed registered value Y and put a = −12Y. The eight possible classes mod 25, columns Y, Y⁴, a, a⁴, a⁵−a, and (a⁵−a)/5 mod 5, are

6 21 3 6 15 3
8 21 4 6 20 4
9 11 17 21 15 3
12 11 6 21 20 4
13 11 19 21 5 1
16 11 8 21 10 2
17 21 21 6 5 1
19 21 22 6 10 2

Each last column is nonzero. No residue has fifth power a, and a has exact first order of divisibility by 5 in a⁵−a. Reduction of a putative 5-adic fifth root mod 25 therefore contradicts the registered clause. In the notation of definition 3.1 of Manvir Jaswal, *Real multiplication and the generalized Fermat equation x⁵+y³=zᵖ*, https://manvirjaswal.github.io/papers/x5-y3-zp/jaswal-x5y3zp.pdf, this locates 5|X, 5∤Y in class B. Translating the Kummer polynomial around a gives an Eisenstein certificate since the four intermediate coefficients are 5a, 10a², 10a³, and 5a⁴. The two new modules are drafted against public mathlib interfaces; they still await a native checker receipt.

## Passage to actual sextic roots

Write X=5k and F(U)=U⁶+50kU³+12YU+125k². For any root β of β⁵=a over the 5-adic field, substituting U=β+5s gives F(β+5s)=25G(s), with

G(s)=2kβ³+5k²+(β⁵+30kβ²)s+(15β⁴+150kβ)s²+(100β³+250k)s³+375β²s⁴+750βs⁵+625s⁶.

G mod 5 is linear, with unit slope β⁵. Lifting its simple root in the integer ring of Q₅(β) gives r=β+5s with F(r)=0. Such r cannot be rational over Q₅: r⁵=a mod 25 in the extension, and 25 times its valuation ring intersects Q₅ in 25ℤ₅. Hence Q₅(r)=Q₅(β) by the prime degree. Different β have v₅(β−β′)=1/4, so the balls of radius |5| in which the five matched roots lie are disjoint.

Alternatively F mod5 = U(U−a)⁵ for a nonzero mod 5. Monic simple-root Hensel at 0 gives r₀∈5ℤ₅ and a monic quintic factor Q. Since a−r₀ is a unit and F(a)=a(a⁵−a)+50ka³+125k² has valuation one, Q(a) has valuation one. Reduction of Q(U+a) is U⁵; consequently Q(U+a) is Eisenstein for the actual Frey branch-point polynomial. This shorter route identifies a totally ramified degree-five factor directly. The two root-connection arguments remain under formalization. The global modularity and CM newform comparison remain open.

W9061636 support only, no upstream completion claim.
