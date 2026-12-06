# Six-short fibers and paired quotient sections

Scope: regular ternary translation model (v,k,m)=(2187,3,27), not the unrestricted existence statement. No symmetry assumption and no signed-construction reservation is changed. The hypotheses on the 112-point cap S and its 109 three-dimensional vector hosts are those in ../EXTENSION-112.md and ../CAP-SECTIONS.md, re-read on W102 at the observed head 870e12963241e1ae28e7b579e448a9d86b7083ed.

Fix a host H. Its four short directions form a projective quadrangle, so choose coordinates e1,e2,e3,e1+e2+e3 for them. For each projective point q of V/H, choose a normalized representative and a linear splitting of the quotient. The lifts form an affine three-space F_q of 27 points. Write C_q for the short points in that fiber, in H-coordinates. Any two points of C_q differ in none of the four quadrangle directions (otherwise their projective line would include the corresponding short of H); any three distinct points in C_q have nonzero affine sum. These are exact cap constraints within each fiber.

## Six is the local maximum

Enumerate the partial functions from F3^2 to F3 (four choices per input, including undefined). This contains every eligible subset because e3 is one of the forbidden differences. Reject a pair whose difference is parallel to any of the four directions; reject an affine triple of sum zero. The numbers for sizes 0 through 6 are 1,27,243,864,1080,162,27; there are no larger subsets. All 27 size-six sets are the distinct translates of

    {(0,0,0),(0,1,2),(1,0,2),(1,2,1),(2,1,1),(2,2,0)}.

Thus each of the 40 fibers has at most six shorts, and the 108 exterior shorts distribute among these exact local cap shapes. The proof works for short points of zero weight as well as positive weight.

## Two six-fibers constrain their entire quotient line

Let two distinct quotient points carry six shorts. Their normalized representatives x,y are independent; the other two projective points of their quotient line have representatives x+y and x-y. Because both six-sets are translates of the same shape, changing the linear splitting by a map into H can normalize the first two to that shape C simultaneously. This change preserves the cap and every fiber size.

For the remaining fibers write B and E for their short sets. The cap condition from the first two implies B is disjoint from C+C, and E is disjoint from C-C. Each forbidden sumset has 19 points. The 81 eligible subsets of each eight-point complement (including empty) have histogram (1,8,24,32,16) by size. The cross-relations among all four fibers further require E disjoint from C+B and -(C+B), since (x+y)+y=x-y and -(x+(x+y))=x-y over F3. Test all 81^2 pairs. Equivalently use the direct projective-point dependence test in F3^5 with the fixed quadrangle included.

The exact surviving pair-size counts are:

| |E=0|E=1|E=2|E=3|E=4|
|---|---:|---:|---:|---:|---:|
|B=0|1|8|24|32|16|
|B=1|8|16|0|0|0|
|B=2|24|0|0|0|0|
|B=3|32|0|0|0|0|
|B=4|16|0|0|0|0|

Consequently **the other two fibers contain at most four shorts in total; if both are nonempty they contain exactly one short each.** In particular there cannot be three six-fibers on a projective quotient line. The quotient points of six-fibers themselves form a cap in PG(3,3). The four-fiber section of a quotient line containing two six-fibers has at most sixteen exterior shorts, and at most fourteen if the other two fibers are both nonempty. This is a new symmetry-independent necessary geometric constraint; it does not prove a complete host partition or the root theorem.

## Verification

The independent physical-point JavaScript enumeration at e059ee65c17baa05fdc087f1ada99278e92d698d (verify-six-short-fibers.js, blob d2485c2c4d363ea83da0e333a76c474746e7adba) enumerates all 4^9 partial functions directly, tests pair differences and affine triples, verifies all 27 translates, and reconstructs the actual five-dimensional projective points for each pair of residual sets. Its collinearity predicate tests all four nonzero coefficient pairs after scaling the first coefficient to one. It completed with exact histograms above; the committed source was read back byte-for-byte. An independent Python bitmask cap extension and sumset test was also executed with the same counts (source publication follows separately). No Lean kernel result is claimed. All data are necessary-condition cap configurations, not ambient geometry witnesses.
