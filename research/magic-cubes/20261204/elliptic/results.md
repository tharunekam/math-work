# Elliptic quotients of a two-chord family

## Scope

The construction below is sufficient for a square with nine cubes if its last two conditions have a positive distinct solution. It parametrizes a particular way to extend a cube rectangle. A square from a different extension need not occur. No positive nine-cube square or unconditional impossibility theorem was found.

## The two chords

Normalize a positive taxicab rectangle, by common rational scaling, to the root array

```
t−x  1−y
1+y  t+x
```

Here the opposite roots in the second pair have sum 2. Set `u=t³` and `z=x/t`. The rectangle identity is equivalent to `y²=u z²+(u−1)/3`. The case `t=1` forces `y=±x`, giving repetitions. The raw horizontal chord runs through `(t−x,1−y)` and `(-t−x,-1−y)`. Its slope is `1/t`. The raw vertical chord uses `(t−x,1+y)` and `(-t−x,-1+y)`, with the same slope.

Put `U=−(1+2u)/(1−u)`, `V=3t/(1−u)`, `H=−3t²/(1−u)`, `J=(2+u)/(1−u)`. The horizontal third pair is `(G,I)=(Ux+Vy,Hx+Jy)` and the vertical third pair is `(E,F)=(Ux−Vy,Hx−Jy)`. With `a=t−x`, `b=1−y`, `c=1+y`, `d=t+x`, the additive array is

```
a³ b³ E³
c³ d³ F³
G³ I³ N
```

The missing entry `N=G³+E³−a³` is a cube exactly when `N/t³=v³`. Substitute the conic equation to obtain

```
v³ = A z³ − 3z² + B z − 1
A  = −(17u³+129u²+69u+1)/(1−u)³
B  = 3(u²+10u+7)/(1−u)².
```

This is a genus-one cubic for `0<u<1`. The discriminant of the polynomial in `z` equals `−1728(2u+1)²(u⁷+17u⁶+147u⁵+865u⁴+2876u³+3390u²+1429u+23)/(u−1)⁹`. Its universal rational point is `O=(0,−1)`. Reversing both chord points by `(r,s)→(−s,−r)` replaces `z` by `−z`. Reversing just one gives the same equation at `t→1/t`, `z→±y`. For the displayed orientation a positive candidate must have `1/4<u<1`, `−1<z<0`, with the rational conic lift. The two individual square constraints in the original normalization are `|z|<1`, `|y|<1`. Test all eight roots, `N`, and distinctness before claiming a witness.

With `O` as elliptic identity and `C(P,Q)` the third intersection of the line between points (tangent for coincident points), addition is `P+Q=C(O,C(P,Q))`. The universal generator tested in `quotient.cpp` is `D=C(O,O)`. Its tangent line has slope `B/3` and its `z`-coordinate is

```
−9(u−1)²(u+2)²/((2u+1)(u⁴+2u³−39u²−40u−86)).
```

The square class for its remaining lift is `3(u−1)(4u¹⁰+20u⁹−36u⁸−21u⁷+4467u⁶+11493u⁵+41637u⁴+69360u³+69300u²+32576u+7396)`.

## The other fibration

Let `W=(1−u)v`. At fixed `z`, the equation is the plane cubic

```
W³ = (−17z³+3z²−3z+1)u³ + (−129z³−9z²−27z−3)u²
   + (−69z³+9z²+9z+3)u − z³−3z²+21z−1.
```

It contains two sections `P=(1,−6z)`, `Q=(−1/2,3(z−1)/2)`. Their secant has `W=(1−5z)u−z−1`. Its third point has `u=4/(3z−1)²`, `y²=(z+1)²/(3z−1)²`. These identities produce a repeated whole row or column, not a distinct square. After the base change `t=s²`, the split sections `z=(1±2/s³)/3` and `v=((1−5z)s⁶−z−1)/(1−s⁶)` provide two generators for a new subgroup to search. They are collinear with `O` and their sum in the elliptic group is `D`.

The polynomial discriminant in `u` is `629856 z³(3z+1)(3z²+1)²(3z⁴−2z³+6z²+1)`. The only singular rational parameter in the strict interval `−1<z<0` is `z=−1/3`. At this value `W³=8(u+2)²(10u−7)/27`, so write `q³=(10u−7)/(u+2)`. The special-fiber conditions reduce to `t³=(2q³+7)/(10−q³)` and `(3y)²=4t³−3`.

## Reproducible finite results

Run in this directory with `g++ -O3 -std=c++17 NAME.cpp -o NAME`. The exclusions are external finite computations. Each sieve conservatively leaves sections with a pole or bad reduction as possible at that prime.

| Command | Parameter domain and result |
|---|---|
| `./quotient 20000 30` | All 89,986,516 reduced positive `t=a/b`, `max(a,b)≤20000`, `1/4<t³<4`, `t≠1`, and `±jD`, `1≤j≤30`. All 5,399,190,960 failed a local square test. An independent homogeneous implementation checked all 5,224,740 nonsingular modular bits, with no false rejection. |
| `./quotient2 3000 8` | Two split sections on `t=s²`. For 1,128,934 reduced `s`, and 142 coefficient pairs `0<|n|+|m|≤8` excluding individual positive generators, all 160,308,628 failed a local square test. |
| `./dual 2000 7` | All reduced `z=−a/b`, `0<a<b≤2000`, and 110 combinations of `C(P,P)` and `Q`, with identity `P`. Exclude `P`, `Q`, and their universally degenerate third secant. The 110 survivors out of 133,824,570 were exactly the 110 coefficient pairs on the singular fiber `z=−1/3`, where group arithmetic does not apply. |

`variable.cpp` tests two-dimensional moving taxicab rectangles from `0<k<1`, `h>0`, `w=(k⁶−1)/(3h)`, `A=(h+w)/2`, `B=(h−w)/(2k)`, `a=A−1,b=B−k²,c=A+1,d=B+k²`. The run `./variable 20 100 5` tested 181,103 positive specializations with 56 choices of each axis extension and no surviving ninth cube in 567,939,008 candidates. `rankseeds.cpp`, `group.py`, `ranksearch.cpp`, `checkrank.py` independently generated exact rational pairs on common cubefree twists; at height 2000 there were 69,609 generated two-by-three rectangles and 28,957,344 completion choices. All 808 modular survivors were exactly chart poles or repetitions. These results have no implication for unrestricted group coefficients or point heights.

For a separate infinite family with exactly eight positive cubes, take `k=1/2` in the preceding moving rectangle. Put `e=c(2a³−c³)/(a³+c³)`, `f=a(2c³−a³)/(a³+c³)`. For the new row use `m=(b+c)/(a+d)`, `l=b−ma`, `r=−3m²l/(m³−1)−a+d`, `g=−(mr+l)`, `i=−r`. At `h=20`, the roots `a,b,c,d,e,f,g,i` have residues `38,37,40,16,27,36,18,19` modulo 43. Their missing ninth entry `N=e³+g³−a³` has residue 12, a noncube. Exact intervals are `0<e<1`, `8<f<8.5<a<9<c<11<19<b<20<d<21<199<g<i<201`, and `N>0`. The same conclusions hold for `h=20+43/n`, `43` not dividing `n`, for sufficiently large `n`. All formula denominators at 20 are units modulo 43 and the formulas are continuous there. The ratio `c/a` varies strictly with `h`. Common denominator clearing and semimagic reindexing give infinitely many nonsimilar examples with eight cubes.

## Singular fiber descent

Let `t=A/B` be in lowest positive terms. The reduced denominator of `q³=(10A³−7B³)/(A³+2B³)` is `(A³+2B³)/gcd(27,A³+2B³)`. If 3 does not divide `A³+2B³` then `A³+2B³=C³`, contradicting the classical theorem on distinct three-term arithmetic progressions of nonzero signed rational cubes, applied to `−A³,B³,C³`. Otherwise `3` does not divide `AB`, and the two cubes `A³,B³` are equal modulo 9, so `v₃(A³+2B³)=1`. Thus both `(t³+2)/3` and `(10t³−7)/3` are rational cubes. Equivalently four integer cubes occur at the four affine positions `0,1,3,10`. The separate square condition puts `(t,(3y−1)/2)` on `243.a1`: `V²+V=t³−1`, with Mordell–Weil group generated by `(1,0)` according to the L-functions and Modular Forms Database.

Two explicit genus-two quotients of the relation `(t³+2)(10−q³)=27` are available. For `r=tq`, the quadratic equation for `t³` has discriminant `r⁶+94r³+49`. For `s=t/q`, the discriminant of its quadratic equation for `q³`, divided by 4, equals `25s⁶−17s³+1`. Each sextic is separable. A nontrivial point must lift through both covers, and it must pass the separate square test. This leaves the classification of rational points open. The second curve's Jacobian has rational 3-torsion from the four points with `s=0` or `s=∞`; this does not force all its rational points to be torsion.

The singular case has now been fully excluded by a computer-assisted genus-two classification. The archived official Magma V2.30-1 transcript for `Y²=r⁶+94r³+49` reports Jacobian rank 1, proven full Mordell–Weil group `Z/3 × Z/3 × Z`, and gives all rational points: `(r,Y)=(0,±7),(1,±12)` and the two points at infinity. For a positive singular-fiber candidate `u=t³>3/4` (as `y²=(4u−3)/9` and equality cannot yield rational `t`), hence `q³=(10u−7)/(u+2)>0`. Thus `r=tq` is positive finite and can only be 1. Substituting gives `10u²−8u−2=0`, whence the unique positive root is `u=1`. This is the repeated-root degenerate case. The computation closes only `z=−1/3` in this two-chord family.

## Specializing the second elliptic fibration

For the cubic `f(U)=aU³+bU²+cU+d` above at fixed `z`, set `H=(b²−3ac)U²+(bc−9ad)U+c²−3bd` and `G=2f'H−3fH'`. The identity `G²=4H³−27disc(f)f²` gives the rational map from `W³=f(U)` to the 3-isogenous Mordell model `Y²=X³−432disc(f)`, with `X=4H/W²` and `Y=4G/W³`. All tested target points are inverted by finding every rational root of `X³ f(U)²−64H(U)³`; exact tests then require that `f(U)` and `U` are cubes, that `U z²+(U−1)/3` is a square, and that all nine resulting roots are positive and distinct. The target group's points themselves need not lift.

`dualrank.gp` and `dualdata.gp` use PARI/GP 2.17.2 locally to determine independent specialized points. `dual-independent-basis.txt` records each `z`, minimal model coefficients `a3,a6` (all other coefficients vanish), coordinate scale and shift to the large Mordell model, rank, and coordinates of the independent points. All 21 selected fibres had rank bounds agreeing at 3 or 4 and trivial torsion. These 21 bases were subsequently proven saturated by the independent eclib 20250122 automatic saturation routine, with initial finite index bounds between 3 and 247. All 21 runs reported success, index one, and no incomplete primes (`saturate-dual.log`). Thus the coefficient ranges use full Mordell–Weil bases of the covariant target curves.

`./fullbasis dual-independent-basis.txt 65 25` enumerates 34,897,720 nonzero points up to sign, across sixteen rank-three fibres with each coefficient at most 65 in absolute value and five rank-four fibres with each coefficient at most 25. At each good prime it enumerates all simultaneous cube and square residues, computes allowable covariant `X`-coordinates in the minimal model, retains target points reducing to infinity, and admits each finite covariant image of a projective source point `[1:w:0]`, where `w³=a` and `X=4(b²−3ac)/w²`. The original implementation omitted this last case; after the correction both radii were rerun from scratch, with identical survivors. Each fibre had one surviving coefficient vector. `python check_fullbasis.py dual-independent-basis.txt fullbasis.out` recovered exactly one rational `U` at each survivor, always `U=1`. The corrected verification is recorded in `fullbasis-check.log`. The covariant uses only the target x-coordinate for elimination: changing the sign of a target point preserves its x-coordinate, so searching up to that sign suffices. At good reduction the finite source points with `W=0` map to target infinity, since the binary cubic is separable and its Hessian is nonzero at a simple cubic root. A positive rational affine source with `W=0` cannot be a witness. This is a bounded exclusion among independent specializations, including points outside the universal subgroup.

## Divisibility of the universal tangent section

For the ten rational parameters `t=3/4,7/9,9/13,12/13,13/16,12/19,13/19,16/19,16/21,19/21`, the universal tangent point `T=C(O,O)` is primitive in the actual pointed elliptic quotient, independently of its rank. Let `ψ` be its Hessian covariant to `E':Y²=X³−432disc(f)` as above, `p=ψ(O)`, and `λ(P)=ψ(P)−p`. Since a pointed morphism between elliptic curves is a group homomorphism, `λ` is additive. Local PARI/GP confirms `ψ(T)=−2p`, trivial rational torsion on `E'`, and no rational zero of `f` in each case (`division_relation.gp`, `division_relation.log`). eclib automatic saturation of the single point `p` gives index one in every case (`t-division.in`, `t-division.log`). If `T=ℓQ` for a prime `ℓ`, then `ℓλ(Q)=−3p`, forcing `ℓ=3` by primitivity of `p`. Trivial rational torsion then implies `ψ(Q)=0` on the target. Its preimages are the zeros of the cubic-root coordinate, hence rational preimage would require a rational root of `f`. The nonzero leading coefficient rules out a zero of this coordinate at projective infinity. Thus the section has no nontrivial rational divisions. This leaves the possibility of independent specialized points.

## Fixed-gap Jacobians and the classical Chabauty rank condition

For fixed distinct offsets `0,a,b`, let `C` be the smooth genus-ten curve with affine equations `x³=t`, `r³=t+a`, `s³=t+b`. Projecting to `(x,r)`, `(x,s)`, and `(r,s)` gives three elliptic torsors with rational infinity points. A fourth elliptic quotient has `(t,R)` with `R=xrs` and `R³=t(t+a)(t+b)`. The three genus-two quotients come from `Z=xr/s`, `xs/r` and `rs/x`. For the first, `W=2t+a−Z³` gives `W²=Z⁶+(4b−2a)Z³+a²`. The other two follow by relabeling. Every putative third row yields a finite rational point on all three genus-two curves. For each point one recovers `t=(W−a+Z³)/2` and then checks the three rational cube conditions and distinctness exactly.

The seven quotient Jacobians give a product isogeny over the rationals to `Jac(C)`. Their maps are defined over the rationals. To verify independence after adjoining a primitive cube root of unity, use the three deck operations that multiply `x,r,s` by that root independently. For the first elliptic quotient the regular differential is a multiple of `dx/r²`, with deck character `(1,1,0)`. The second and third use `(1,0,1)` and `(0,1,1)`. The other four quotients are cyclic covers of the `t`-line; their differentials have only the nontrivial characters generated by `(1,1,1)`, `(1,1,2)`, `(1,2,1)`, and `(2,1,1)`, respectively. The invariant spaces vanish since the base line has genus zero. The seven character orbits, taken up to sign, are disjoint. Their dimensions sum to ten; thus pullback of the seven Jacobian factors is an isogeny.

For each of the 55 smallest normalized positive seed offset pairs in `smallseeds.py`'s table, PARI found rational torsion orders `(1,1,1,3)` on the four elliptic factors (`ellquotrank.gp`, `ellquotrank.log`). The first three have a finite rational point besides their identity; the fourth has the three finite rational branch points and the rational point `(t:R:S)=(1:1:0)` at infinity. Each therefore has rank at least one.

Each genus-two quotient has rank at least two on these 55 seeds. Embed the two given translations by subtracting the same rational infinity point. At each chosen good prime whose Jacobian order has 5-adic valuation one, multiply the two reduced divisor classes by `#J(Fp)/5` to obtain their ratio in the cyclic 5-subgroup. Two different projective ratios prove that the two classes are independent modulo 5, and one further good prime with group order prime to 5 rules out rational 5-torsion. The arithmetic uses Cantor addition on an odd-degree model found from a finite-field Weierstrass point, with PARI computation of Frobenius orders. For the seed of root rows `(2,9,33)`,`(15,16,34)`, `a=721`, `b=35929`, the first two primes are 23 and 107, giving ratios `(1,3)` and `(1,4)`, and `#J(F11)=144`. Certificates for all 165 genus-two quotients are in `genus2_sieve.log`, `genus2_redo.log`, `genus2_torsion.log`, with source `genus2_independent.gp`. Thus on all 55 seeds the rank of the full genus-ten Jacobian is at least `4+3×2=10`. Standard Chabauty's rank-strictly-less-than-genus hypothesis is unavailable on these fibres; this does not determine their rational points.

## Weighted gap-999 lattice

For `v=317547/471211`, `D=v(1−v)=48795542208/222039806521`, the weighted curve is `E':Y²=X³+16D²`. The full rational group has rank four and a rational torsion generator `U=(0,4D)` of order three. On the minimal model `[0,0,1,0,376231738071445918002]`, the four starting points `P0,P1,P2,G` in `weighted999-sat.in` had proven index bound 140. Automatic eclib saturation reports index one, all primes checked (`weighted999-sat.log`). The independent rank computation on this curve is in the algebra team's `seed_rank_higher.txt`.

With `K1=P1−P0`, `K2=P2−P0`, the earlier four search directions `K1,K2,3P0,3G` span a subgroup of free index 9. The cube-class map `α(P)=[Y+4D]` also detects the order-three torsion. For `i,j,k=0,1,2`, the product `α(P0)^i α(G)^j α(U)^k` is trivial precisely at `(0,0,0),(1,1,0),(2,2,0)` by exact numerator and denominator cube tests (`weighted999_kernel.py`). Thus the complete kernel has basis `K1,K2,P0+G,3G`. The old group was a subgroup of this kernel of index three. This yields two additional cosets for the weighted pivot search and makes its coefficient lattice scope exact.

The weighted corner also admits an independent rank-four elliptic projection. Write `d=Y1−Y0`, take `z³=(Y−Y0)/d`, and use `X³=X0³+2dY0 z³+d² z⁶` on the old curve. Set `X'=X0X/z²`, `Y'=X0³/z³+dY0`. Then `Y'²=X'³+16d²D²` and `z³=X0³/(Y'−dY0)`. The new minimal model is `[0,0,1,0,9381181825512]`, with rank four, order-three rational torsion, and four full free basis points certified by PARI and eclib (index bound 93, index one). Its full basis box with four coefficients in `[-35,35]`, across all three torsion shifts, comprises 76,235,043 points. `corner2_sieve.cpp` uses the three cube classes for `z³`, `(Y+4D)/(Y0+4D)`, `(Y−4D)/(Y0−4D)` at good primes, retaining points reducing to infinity and the pole `Y'=dY0`. Each of three survivors was checked over the rationals. They are the point at infinity and the two known repeated columns (`corner2-verify.log`), as distinct from the coefficient search on the original weighted curve.

## Obstruction for nonconstant rational families of rank one

For a nonconstant rational weight v(s), even the pivot and two distinct compatible columns in the weighted construction must generate Mordell–Weil rank at least two over Q(s). The proof recenters at any hypothesized rank-one generator, aligns its torsion shifts by 3-descent, and finds at least three branch points on the required cubic cover. It includes rank-preserving base changes that acquire division points. The complete hand proof, with just four elementary exceptional pairs, is in rank-one-family-obstruction.md. A second proof for old sections giving genus at least seven for originally admissible pairs is in universal-sections-audit.md. These results do not exclude isolated rational weights or a rank-two rational family.
