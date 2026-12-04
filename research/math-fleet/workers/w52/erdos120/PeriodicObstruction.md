# An octave obstruction independent of the chosen period

Put A={2^{-2^n} : n≥0}. Suppose a periodic set of holes has period P>0 and, in the circle of circumference P, consists of m arcs whose summed normalized lengths are ε. Overlaps may be counted repeatedly. Assume it intersects sA+b for **every** b and every slope s in [1,2]. Then for every nonnegative integer J,

    1 ≤ (J+1) ε + m · 2^{-2^J}.

In particular, to achieve ε ≤ 1/(2(J+1)), one needs at least 2^{2^J}/2 arcs in a single period. Choosing a much shorter period by itself does not improve this bound. The assertion concerns periodic holes with finite interval complexity on a full octave of scales.

**Proof.** Choose an integer k for which 1 ≤ P·2^k < 2 and use the single slope s=P·2^k. Normalize by P. The residues of sA/P modulo one are the fractional parts of 2^{k-2^n}. Every term with 2^n ≤ k is an integer and contributes only the zero residue. Write i for the smallest index with k < 2^i. All subsequent coordinates equal the positive numbers 2^{k-2^{i+j}}, j≥0. If k≥0 then

    2^{i+j} − k ≥ 2^j.

For instance at j=0 the inequality is the definition of i, and doubling the previous right and left exponential bounds gives the next step. When k<0 one has i=0 and the same inequality immediately. Apart from the first J unmatched residues, the pattern thus lies in the single arc [0,2^{-2^J}] containing zero.

For each of the J point residues, the set of translations hitting a hole is a translate of the union of holes and has normalized measure at most ε. For the remaining arc of width d=2^{-2^J}, enlarge each of the m hole arcs on one side by d. The union of the resulting arcs has normalized measure at most ε+md; an arc that wraps around contributes at most its unwrapped length. All translations were assumed to hit, and their normalized measure is one. Adding these J+1 contributions proves the claim.

If ε≤1/16, take J=7. Even on this single octave the hole requires at least 2^127 arcs per period. A single interval per period has cost at least 1/2 at this pattern: at the selected slope the whole pattern fits into a semicircle (all unmatched residues are ≤1/2), so a strictly shorter interval can be avoided by a translation.

This does not exclude countably many intervals or address arbitrary nonperiodic holes. In particular, a measured upper bound for a particular periodic construction must control its interval count as well as its period. The finite 257-cell certificate in GridBlockers.md applies on a narrower slope window.

The natural-number numerator and denominator estimates have separate Lean declarations in DyadicPhases.lean. The circle-measure argument in this note is an ordinary mathematical proof.

## The optimum for a single closed arc is attained

The exact threshold over all periods is **one half**, and the unit-period union of closed intervals from each integer to that integer plus one half attains it. To see this directly, write the translation modulo one as t in [0,1). If t<1/2, use a sufficiently small positive term of the sequence so the translated point is still below 1/2. If t≥1/2, first try the pattern point 1/2. The value t+s/2 is at least 1; if it is at most 3/2 it hits the next closed arc. Otherwise t+s/4 is greater than 1 because s/4≤1/2, and is less than 3/2 because t<1. This covers the endpoints s=1 and s=2 as well. The necessary half-width for every possible period and this matching upper construction are both proved in the theorem `Erdos120.SharpSemicircle.sharp_single_arc` in SharpSemicircle.lean. The finite-interval count inequalities in this note are separate arguments.
