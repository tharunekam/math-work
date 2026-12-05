# Weighted obstruction to concentration on a cone

Use the hypotheses and notation of the W102 [hyperplane-section count](https://github.com/tharunekam/math-work/blob/b64214ec2bc8459016e98b38bdd3a4be5cb333ce/research/lefttosolve/mo-460505/w102/constructions/CAP-SECTIONS.md). Write S for the 112 short directions, d(s) for the number of the 109 vector planes through s, and w(s)=(d(s)−1)/3. Each w(s) is a nonnegative integer and their sum is 108.

Fix a nonshort projective point p. Project from p to PG(5,3). Take any k-cap K in the quotient and let C be its complete inverse image, consisting of three nonvertex points over each member of K. The unique vector plane B through p projects to a line. Set e=|π(B)∩K|, which belongs to {0,1,2}. The section bound is

    Σ_{s ∈ S outside C} w(s) ≥ k − 36 − e.

Indeed, exactly 3e points of B belong to C. Each of the other 108 vector planes projects isomorphically onto a projective plane, which can contain at most four members of the quotient cap. Summing |H∩C| over all 109 vector planes yields at most 432+3e. The same incidence count weights every nonshort point of C once and each short point s of C exactly d(s) times. Its value is 3k+3Σ_{s ∈ S∩C} w(s). Subtract the resulting upper bound on the inside weight from 108.

In particular at least 18 units of short-direction weight must lie outside the full cone over any 56-cap. The other three short points of each vector plane through s are distinct across these d(s) planes; two distinct vector planes meet at most in one projective point. Thus 3d(s)≤111 and w(s)≤12. At least two distinct short points lie outside every such cone. This excludes a single-point modification of any two-per-generator 112-cap, including modifications without an empty hyperplane. If the vertex itself is short, each generator through it can contain at most one additional short, so at least 56 of the 112 shorts already lie outside C.

The underlying counting principle also applies to a quotient set K with arbitrary plane intersections. For nonshort p the exact formula is

    Σ_{H ≠ B} |π(H)∩K| + 3|π(B)∩K| = 3|K| + 3Σ_{s∈S∩C}w(s).

This identity follows directly from point multiplicities and is independent of the choice of the 36 rooted native supports. The coefficients above specialize it using the four-point projective-plane cap bound.
