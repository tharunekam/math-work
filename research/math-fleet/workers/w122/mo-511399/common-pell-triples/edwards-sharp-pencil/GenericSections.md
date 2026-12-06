# Generic rank and polynomial inputs on the sharpness pencil

Fix an integer r≥2. Write b=r², a=b−1 and c=a+b t². The full rational group over Q(t) of the split curve

    Y²=(X+bc)(X+ac)(X+ab)

is its rational two-torsion plus Z·P, where P=(0,abc). The positive target solutions use x=X/(abc). The complete list of polynomial target abscissas over Q[t] is −1/a, −1/b, 0 and (t²−1)/a. Thus specialization and base change are essential to the further positive inputs exhibited in this packet.

## The surface and its generator

The root differences are c, b²t² and a(bt²−1), up to sign. At each simple root of c and of bt²−1 precisely two roots collide to order one, giving four geometric I₂ fibres. At t=0 they collide to order two, giving I₄. After X=t²X′, Y=t³Y′ the three roots at infinity are distinct. These comparisons also show minimality. This Weierstrass fibration over the projective line has fundamental line bundle of degree one and is a rational elliptic surface. Its geometric Néron–Severi lattice is unimodular of rank ten. Shioda–Tate gives geometric Mordell–Weil rank 10−2−(4−1)−4(2−1)=1. We use the Shioda height pairing and discriminant formula. [Shioda, Some remarks on elliptic curves over function fields](https://smf.emath.fr/system/files/filepdf/AST_1992__209__99_0.pdf)

The section P avoids the zero section. It meets the nonidentity component at the two I₂ fibres over c=0, since it passes through their singular point. It avoids the node in every other bad fibre. Its height is 2−2(1/2)=1. There is no odd-order geometric torsion: such a section would meet every identity component since every component group has order two or four, and would have height at least two. There is no geometric point of order four. A branch point can be halved only when both its root differences are squares, and each branch point has a difference with a simple zero. Thus geometric torsion has order four. The trivial lattice has absolute discriminant 4·2⁴=64, so the geometric free generator has height 4²/64=1/4. P is twice that generator modulo geometric torsion.

No rational two-torsion translate of P is divisible by two over Q(t). Use the usual split-cubic Kummer coordinates X+bc, X+ac, X+ab. At a branch point, replace its vanishing coordinate by the product of its two root differences. For translates by O or the branch −ab, the first coordinate retains an odd valuation at c=0. For the translate by −ac, the third coordinate has an odd valuation at bt²−1=0. For the translate by −bc, the second coordinate is −a times a square and is negative in an ordering of Q(t). This excludes every rational half. It also proves that P generates the rational free group, since its geometric index is two.

## Completeness of polynomial abscissas

At the good fibre over infinity P specializes to the same two-torsion as T=(−ab,0). The other geometric two-torsion sections have distinct specializations. Translation gives X(P+T)/(abc)=(t²−1)/a. In the minimal coordinate X′=X/t² this translated section has a pole of order two, so its formal parameter at infinity vanishes to order one. For each nonzero integer n the parameter of n(P+T) has the same order, by the characteristic-zero formal multiplication law. A section nP+T′ can meet O at infinity only for T′=nT. If its X is polynomial then it cannot meet O at any finite place. Its total intersection with O is consequently at most one. The height formula gives n²≤2+2=4.

It remains to translate 0, P and 2P by each branch point. Torsion gives −1/a, −1/b and −1/c in the target coordinate. The last has a finite pole. For P the surviving polynomial values are 0 and (t²−1)/a. The other two translates have poles at c=0. For 2P, the unshifted coordinate has a pole at c=0. The translates by −bc, −ac and −ab have poles at t²=−1, t²=−(b−2)/b and t²=1, respectively. The symbolic verifier uses the rational two-torsion addition formula and checks the numerators at every asserted pole for all b≥4. Negation preserves the abscissa. This proves the list.
