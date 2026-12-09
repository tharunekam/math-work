# A lower gap bound for primary endpoint distances

Let D be the diameter and L the next smaller distance of a finite planar set. Write δ=D−L>0. Consider all primary diameter endpoints, with their complete diameter graph. Suppose

- D≤2L.
- The diameter graph has no triangle.
- No vertex has two neighbors of degree one.

Every two distinct primary endpoints then have distance greater than 2δ/√3. The proof applies directly to arbitrary pairs.

## Pairs with no common diameter neighbor

Let A,B be nondiameter endpoints with no common diameter neighbor. Choose AV=BW=D. The four points are distinct, AW and BV are at most L, and VW is at most D. Ptolemy's inequality gives

\[
D^2\le |AB|\,|VW|+|AW|\,|BV|
   \le |AB|D+L^2.
\]

Consequently

\[
|AB|\ge \frac{D^2-L^2}{D}
       =\delta\left(1+\frac LD\right)
       \ge \frac32\delta
       >\frac{2}{\sqrt3}\delta.
\]

If A,B themselves form a diameter, then |AB|=D≥2δ, which also suffices.

For the two exceptional adjacent pairs in the ten-endpoint path, the opposite perfect-match partners V,W themselves have nondiameter separation. The sharper bound |AB|≥(D²−L²)/L>2δ applies there. This supplies the endpoint separation at both adjacent pairs {0,1} and {5,6}.

## Pairs with a common diameter neighbor

Suppose AV=BV=D. At least one of A,B has another diameter neighbor, since otherwise V has two degree-one neighbors. Relabel so that AW=D with W different from V. Diameter graphs have no four-cycle, so BW≤L. The triangle hypothesis gives VW≤L.

Normalize A=(0,0), V=(D,0), B=(x,y), W=(p,q), and put d=|AB| and Δ=D²−L². Then

\[
x=\frac{d^2}{2D}\ge0,\qquad p\le D,
\]
\[
\Delta+d^2\le2xp+2yq\le d^2+2yq,
\qquad \Delta\le2yq.
\]

The condition VW≤L and the identity p²+q²=D² yield

\[
p\ge D-\frac{L^2}{2D}>0,\qquad
q^2\le \frac{L^2(4D^2-L^2)}{4D^2}.
\]

Therefore

\[
d^2\ge
\frac{D^2\Delta^2}{L^2(4D^2-L^2)}
>\frac43(D-L)^2.
\]

For r=D/L>1, the final strict comparison follows from the exact identity

\[
3r^2(r+1)^2-4(4r^2-1)
=(r-1)^2(3r^2+12r+8)+4(r-1)>0.
\]

This completes the all-pairs separation.

## Twelve-endpoint application

The executable graph certificate checks all 786 twelve-endpoint diameter orbits, retaining the existing cover-at-least-five condition. Exactly 62 diagrams satisfy the displayed graph hypotheses and contain an induced pair of disjoint diameters. Ptolemy on that induced pair gives D²≤2L², hence D≤2L. The certificate checks the preceding pair classification for all 66 endpoint pairs in every retained diagram.

All 40 cover-six diagrams qualify. The other 22 qualifying diagrams have cover five.

The completed global ten-site seven-distance exclusion ensures that these twelve endpoints use at least eight of the nine global lengths. Their minimum is therefore at most the global second-smallest length d₂. Hence

\[
97d_2-112(D-L)>0,
\]

because 112/97<2/√3, as witnessed by 3·112²=37632<37636=4·97².

If any old edge is known to realize the global minimum d₁, the stronger row 97d₁−112(D−L)>0 applies. These rows use consecutive gaps of the ordinary lengths.

The ordinary Kalmanson inequalities alone have zero coefficient on the first length gap. Their feasibility is therefore preserved by increasing that gap. A lower bound on the first old length needs a quantitative upper constraint, such as the perimeter or Jung constraints, to strengthen that particular linear relaxation.

The nine-distance formal root remains open. This note and the executable pair census are ordinary geometric research results.
