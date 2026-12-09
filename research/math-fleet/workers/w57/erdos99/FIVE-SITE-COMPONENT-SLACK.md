# Five-site component slack for original nonunit matchings

Written mathematics, 2026-12-09 UTC, w57 generation 2. Not Lean verified or independently reviewed. Inputs: DEFECT-MATCHING-SIX.md, FULL-FAN-DEFECT-MATCHING.md, SINGLETON-FAN-MATCHING.md. The geometric common-neighbor lemma below is independent of optimality and the matching calculation.

Let A be a finite one-separated planar set, R=1+delta <=21/20, G the plane short-edge graph, H its nonunit subgraph, n=|A|, f the number of actual bounded triangular faces of G and B the number of sites not incident to six such faces. Assume A has no exact unit triangle for the matching result. Write d=3n-|E(G)|.

## 1. Common-neighbor bound (independent)

Any two different sites a,b (not necessarily joined in G) have at most two common G-neighbors. More precisely, at most one lies in each closed half-plane cut out by their line.

Put a=(0,0), b=(s,0), s>=1. For a common neighbor p=(x,y), write r^2=|p-a|^2, h^2=|p-b|^2, both in [1,R^2]. Set A0=R^2-1<=41/400. Subtraction gives x=s/2+(r^2-h^2)/(2s). Thus x>0 and for two common neighbors p,p' we have |x-x'|<=A0/s and x+x'<=s+A0/s. If both lie in the same closed half-plane, y,y' have the same weak sign, so

    (y-y')^2 <= |y^2-y'^2|
      <= |r^2-r'^2|+|x^2-x'^2|
      <= 2A0 + A0^2/s^2.

Consequently |p-p'|^2 <= 2A0+2A0^2/s^2 <= 2A0+2A0^2 < 1. Distinct sites are impossible. This includes points on the line. In particular G has no (not necessarily induced) K_{2,3}.

## 2. Five-site face bound

For any five-site subset C, let e_C count its induced G edges and t_C its induced G triangles. Every such triangle is an actual bounded face of G. Indeed if another site p belonged to its closed triangle, with barycentric coefficients lambda_i, then sum_i lambda_i |p-v_i|^2 = sum_{i<j} lambda_i lambda_j |v_i-v_j|^2 <= R^2/3 < 1, contrary to separation. Straight-line planarity then implies the triangular interior is a face.

Let F_C be the set of actual bounded triangular faces meeting C in at least two vertices. Counting incidences on induced edges gives |F_C|+2t_C<=2e_C: each face with exactly two vertices contributes one edge, each with three contributes three, and each induced edge supports at most two actual faces.

Remove one edge from each induced triangle, taking the union of chosen edges. This removes at most t_C edges, leaving a triangle-free graph on five vertices, still K_{2,3}-free. Such a graph has at most five edges: maximum degree <=2 is immediate; degree 4 forces all four neighbors independent; if maximum degree is 3, choose a vertex of degree 3. Its three neighbors are independent, and the fifth vertex can join at most two of them (otherwise there is a K_{2,3}); it cannot join the chosen degree-three vertex. Thus e_C-t_C<=5. We conclude |F_C|<=10. This saves two over the previous 3|C|-3 bound for size five.

## 3. Tutte–Berge improvement

Use exactly the definitions of SINGLETON-FAN-MATCHING.md: choose X realizing Tutte–Berge, x=|X|, i singleton components of H-X, v=n-x-i, c odd nonsingleton components, c3 and c5 the size-three and size-five component counts, ce the even component count. Let a count good X vertices with no short neighbor in X. That note gives v>=n-6x+a-B, nu=x+(v-c)/2, and the slack decomposition for T=6nu-f. Its class A/B charges still apply: the geometric size bounds concern all F_C while assigned faces avoid F_X; the charges count only faces meeting X. Using the new five-site bound as well as the prior size-three and even bounds yields

    T >= x-B+2c3+2c5+3ce.

All other odd nonsingleton components have at least seven vertices, so

    7c <= v+4c3+2c5-2ce,
    7nu >= 7x+3v-2c3-c5+ce
         >= 3n-11x+3a-3B-2c3-c5+ce.

Substituting x<=T+B-2c3-2c5-3ce yields

    73nu >= 3n+11f-14B+3a+20c3+21c5+34ce
          >= 25n-106d+44,

where the final line uses f>=2n-2d+4, B<=6d and nonnegativity. This improves 16/47 to 25/73 asymptotically. On original optimizers with D>=160, the prior d<=7n/(D delta) gives nu/n >=25/73-742/(73 D delta)+44/(73n). In particular at delta=log(D)/D (for large D), every triangle-free original optimizer has a matching of (25/73-o(1))n nonunit short edges, simultaneously excluding every positive rational squared-distance denominator q<1/(2delta+delta^2).

No fixed-8/D improvement claimed. No deduction of exact equality from the near edges, no diameter-shortening exchange, and no unrestricted Erdős 99 proof. The stronger matching alone is compatible with arbitrarily small expansions of triangular lattice patches. The remaining obligation is to derive a conflicting original-site arithmetic/structural restriction from genuine global optimality, not just bulk density.
