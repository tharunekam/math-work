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
