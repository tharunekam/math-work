# A dense first-order circle pattern on convex points, and a second-order obstruction

This calculation concerns a prescribed deformation of an initially coincident set of named unit circles. No distinct-circle solution for the unrestricted problem is claimed. Exact finite arithmetic is in cubic-jet-stress.json and check-cubic-jet-stress.py. See cubic-radial-second-order.md for integer labels and a smaller certificate with *fixed radial* first velocities; convex-order-and-linearization.md gives an independent grid approach.

## What linearization permits

For N=2k+1 let t=j/k, −k≤j≤k. Write d_t=sqrt(1+t²) and u_t=(1,t)/d_t. These are strictly convex points on a short unit-circle arc. Designate every unordered triple of distinct parameters x,y,z with x+y+z=0 as one named circle incidence. A pair belongs to at most one triple. The number of triples is ceil(k²/2) and minimum point degree is ceil(k/2); elementary integer counts appear in the radial companion. All circle centers at parameter s=0 coincide at 0: they represent **one actual initial circle**.

For edge e={x,y,z}, put b_e=xyz and m_e=−(xy+yz+zx)=(x²+y²+z²)/2. At each of its roots t, t³=b_e+m_e t. Let v_e=(b_e,m_e), r_t=t³/d_t. The velocities v_e are distinct since their coefficients determine the monic polynomial with roots e. Moving P_t(s)=u_t+s r_t u_t, C_e(s)=s v_e gives

    |P_t(s)−C_e(s)|²−1 = s² |r_t u_t−v_e|²   (t∈e).

The linear term vanishes exactly. Because |b_e|≤1, |m_e|≤3/2, and u_t·v_e=r_t, the remaining coefficient is between zero and 13/4, uniformly in k. For each fixed k the points remain strictly convex for small s: the exposing linear functional u_t·x separates u_t from the finitely many other u's by a positive gap. Thus first-order contact equations allow a quadratic number of distinct center velocities with linear point degrees, in strictly convex position. Approximate incidence is not exact incidence.

## What order two requires, even with arbitrary tangential velocities

Consider two-jets P_t=u_t+s(r_t u_t+τ_t J u_t)+s²q_t+o(s²), C_e=s v_e+s² w_e+o(s²), with a quarter-turn J. The scalars τ_t and all vectors q_t,w_e are free. For the specified radial velocities and center velocities, exact second-order incidence requires

    2u_t·(q_t−w_e)+(τ_t−J u_t·v_e)²=0.

On e, J u_t·v_e=(m_e−t b_e)/d_t=m_e d_t−t⁴/d_t. Put Q_t=τ_t+t⁴/d_t. After multiplication by d_t the equation is

    H_t+m_e B_t+m_e² D_t=2(w_e,x+t w_e,y),
    D_t=d_t³,  B_t=−2d_t² Q_t,
    H_t=2(q_t,x+t q_t,y)+d_t Q_t².

Both H and B are unrestricted vertex quantities; in particular a certificate eliminating B does **not** assume radial motion. For e={a,b,c} in index coordinates let L_e(F)=(b−c)F_a+(c−a)F_b+(a−b)F_c. It kills any affine function of the index. Thus L_e(H)+m_e L_e(B)+m_e² L_e(D)=0. Replacing m_e by the integer M_e=a²+ab+b²=k² m_e rescales free columns; multiplying D by any uniform nonzero scalar does not affect solvability of this linear system.

## Eleven-point exact certificate

At k=5 there are thirteen edges. The JSON gives an integer weight for each in lexicographic order. Summing the 13 equations with those weights annihilates every H and every B column separately. The remaining D coefficients, in order −5 through 5, are

    −120, 1200, −5400, 14400, −25200, 30240, −25200, 14400, −5400, 1200, −120.

Scale D by 125 to (25+j²)sqrt(25+j²). The weighted sum, which would have to vanish, now equals

    3780000 − 60000√2 − 1310400√26 + 835200√29 − 367200√34 + 98400√41.

It lies strictly between 2769/125 and 31029/1250. The check uses integer square roots for directed rational bounds, not floating-point rank or cancellation. Equivalently, its rational component is nonzero and the remaining distinct squarefree radicals are independent over Q together with 1. No second-order point or center corrections, nor any choice of tangential first velocities, can repair this first-order split.

## All possible velocities in this pattern

In fact the prescribed velocities represent all potentially splitting directions up to a translation and scale. Let arbitrary first point and center velocities be p'_t,v'_e, and set F_j=d_t(u_t·p'_t). First-order incidence forces F_j=(v'_e)_x+t(v'_e)_y on each edge. On the 11 indices the L matrix has rank exactly 8: its first 8 rows and first 8 columns have determinant −345600, and the three independent functions 1,j,j³ are killed on all sum-zero edges. Thus F is in their span. For k≥5 the same result extends from the central 11 indices by induction: on appending ±l, the triples {−l,1,l−1} and {l,−1,−(l−1)} determine the two new values from earlier ones. The normalization t=j/k does not change the span.

Writing F=A+B t+C t³ gives v'_e=(A,B)+C(b_e,m_e), since two distinct contacts determine the affine function on an edge. Subtract the common translation from all point and center paths. If C≠0, rescale time by 1/C; the normalized velocities are precisely those obstructed above, with point tangential velocities still unrestricted. For any k divisible by five the full pattern contains exactly the normalized k=5 test pattern as a subpattern. Hence every C² exact deformation around this coincident-center configuration has **all first center velocities equal** for these arbitrarily large k.

There is also an all-sufficiently-large-k version. Use the central eleven consecutive indices instead of the spaced subpattern. Their integer M_e and stress are unchanged. The D coefficients above are −120 times the coefficients of the tenth forward difference. Their moments through order 9 vanish; their tenth moment is −435456000. Therefore, as h=1/k→0,

    Σ_j c_j (1+j²h²)^(3/2)
      = binom(3/2,5) (−435456000) h^10 + O(h^12),

with nonzero leading coefficient. This finite Taylor expansion proves the same nonvanishing for all sufficiently large k. It does not impose a uniform lower bound on the unscaled residual.

Neither conclusion implies local rigidity to every order. Angular motion on other scales, paths whose center splitting starts at later order, different contact patterns, or configurations not close to this common circle are not controlled. The full unrestricted little-o theorem remains open.

**Subsequent result.** The jet obstruction alone did not control later-order splitting. The additional exact projective incidence dependency and sequence normalization in cubic-local-rigidity.md now exclude *all* nearby distinct-center configurations of this specific labeled pattern for each fixed k≥5. This still does not imply unrestricted sparsity.
