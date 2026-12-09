# Global translation-orbit congruence excludes q=0 and completes the linear symmetry obstruction

**Theorem (conditional).** A regular ternary translation witness at (v,k,m)=(2187,3,27) has trivial linear automorphism group. This does not exclude asymmetric translation witnesses or the unrestricted registered MO 460505 statement.

Inputs: CAP-SECTIONS.md (109 vector hosts, 112 shorts), SYMMETRY.md (nonvector translation stabilizers have size 1 or 3), CHART-NORMAL-FORM.md and AFFINE-COMPANION-PLANE-ORBITS.md (residual Jordan type and invariant exterior plane counts). The prior complete group restriction is pointwise-nine/LINEAR-GROUP-ORDER-THREE.md at 2d93569ab015c6f9df75411886fc6d6fc924960e. FIXED-POINT-LINE-DOUBLE-COUNT.md (3cb6bf77558e193120bfb465d6700daa503c7cac) excludes q=2 and NO-Q1.md (7d3e9cee246b704dcd6ed18757f40cd7f005bbf6) excludes q=1. The new q=0 argument does NOT require the expensive U>=5 exclusions or any new finite search.

## 1. Global count of stabilized nonvector translation orbits

Let V be the translation group of order 2187. Every noncollinear unordered triple generates a unique plane. A plane has 27 points and 117 lines, each with three points. There are 796797 lines in the entire space. Thus the plane count is

    (binom(2187,3) - 796797)/(binom(27,3) - 117) = 619731.

The 109 vector hosts have 81 cosets each, accounting for 8829 distinct planes. Every nonvector plane has translation stabilizer of order 1 or 3; the latter is a short direction (SYMMETRY.md and STABILIZED-PROJECTION.md). Let C count ALL nonvector translation orbits with order-three stabilizer, and D count ALL free nonvector translation orbits. The remaining 610902 planes give

    729 C + 2187 D = 610902,
    C + 3 D = 838,
    C = 1 (mod 3).

These counts include planes not invariant under any chosen linear symmetry.

## 2. The action on the entire set of stabilized orbits

Suppose g=I+N has order three and Jordan type (3,3,1). Put H=ker N, E=ker N^2, F=im N^2, M=im N, as in AFFINE-COMPANION-PLANE-ORBITS.md. In the remaining q=0 case, no short direction in H lies in F.

The map g permutes the C stabilized translation orbits, because g is linear and maps a stabilizer S to gS. If such an orbit is fixed, its stabilizer S is an invariant one-dimensional short vector subspace. An order-three element acts trivially on a one-dimensional ternary space, so S lies in H. Since q=0, S is outside F. Consequently the fixed orbits of this action are EXACTLY the U orbits counted in section 4 of AFFINE-COMPANION-PLANE-ORBITS.md, with no additional invisible stabilized orbits.

For clarity, every such orbit has a genuinely g-fixed representative: if gP=P+c, then g^3 P=P implies N^2 c belongs to S. But N^2 c belongs to F and F intersects S trivially, so c belongs to E. Since E=M+S, the equation c+Nx in S has solutions, and precisely 9 distinct translates P+x modulo S solve it. Conversely any fixed stabilized orbit necessarily has S outside F, as above.

Since all other orbits of the permutation g have size three,

    U = C = 1 (mod 3).

## 3. The exterior-point count has the opposite residue

In q=0, there are no invariant vector hosts other than H (CHART-NORMAL-FORM.md). For g itself, the nine H-cosets in E are its invariant vector planes. The invariant nonvector planes all avoid E (AFFINE-COMPANION-PLANE-ORBITS.md, section 3). Independently: a nonfixed orbit inside E is an ordinary affine triple with nonshort direction in F, so it generates its H-coset and cannot lie in a nonvector plane. A nonvector fixed plane meeting H would contain exactly three fixed points on a geometric line, by the intersection bound and the point-orbit congruence. It would then have exactly one invariant line, as there are no moved invariant geometric lines in q=0 (section 1). This is impossible because its 117 lines have a fixed-line count divisible by three.

There are 2187-243=1944 exterior points, in 648 cycles of g. Each exterior cycle is a noncollinear triangle, so belongs to a unique invariant plane. Each such plane contains 27 exterior points and 9 cycles, giving exactly 72 invariant exterior planes.

An invariant stabilized translation orbit contributes exactly 9 fixed planes, as shown above. A free translation orbit contributes either zero or 27 fixed planes, because its translation-fixed equation is c+Nx=0 and the kernel of N has 27 elements. If A counts the free translation orbits with a fixed representative, then

    9 U + 27 A = 72,
    U + 3 A = 8,
    U = 2 (mod 3).

This contradicts section 2. Equivalently, this is the q=0 specialization of the first affine-companion equation with r=B_0=0. No bound on U and no auxiliary packing computation is needed.

## 4. Consequence and scope

The residual Jordan type (3,3,1) is now excluded for all q by this argument and the previously pinned q=1,2 exclusions. Combining with the earlier complete linear group restriction yields |G|=1. In particular the normalizer of the regular translation group in the incidence automorphism group consists exactly of translations: a permutation normalizing the regular elementary-abelian translation action is affine, and its linear factor must be an automorphism fixing zero. This does not establish that the translation group is characteristic or that all automorphisms are translations.

The two counts above use ordinary unordered triples and exact orbit-stabilizer, not an assumed classification of the nonvector planes. They exclude the entire q=0 family even if all the earlier U-packing restrictions are removed. This proof has not been Lean-kernel checked. The registered unrestricted existence problem remains open, and no constructive reservation or W124 work is changed.
