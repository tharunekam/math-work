# Eighteen vertices, with fifteen or sixteen common neighbours

Let P(n,c) be the maximum number of triples in a tetrahedron-free family with a designated pair of codegree c. Then P(18,15)=476 and P(18,16)=471. The two labelled witnesses in witnesses.json are physical families. Every binary mask is a triple on {0,…,17}. The verifier checks each of the 3,060 four-sets for each witness.

Remove the designated pair. Its remaining 16-point family has q≤335 triples. If every remaining vertex completes the pair, at most one root can complete each of the 120 old pairs. This gives the upper bound 335+120+16=471.

Suppose the unique old outsider is z. Write s for the independence number of z's graph link in the old 16-point family, and let D be the old neighbours joined to z in both root links. Among the fifteen common neighbours let H count pairs appearing in neither root link. Each old link edge between two elements of D must be one of those H pairs: either root would otherwise make a tetrahedron with z. Deleting at most H points from D thus leaves an independent set. Root links contain at most 120+|D|−H pairs altogether, so the whole family has at most q+s+135 triples.

It remains to bound q+s by 341. For s≤6 use q≤335. Among the full catalogue of 958 old families with q=335, all 15,328 rooted links have independence number 5 or 6. Thus s=7 implies q≤334.

For eight independent points, sum the numbers of triples on the fifteen restrictions obtained by deleting a point other than z. The sum is 12q+d, where d is the ordinary degree of z, and d≥q−275 since the centre deletion has at most 275 triples. Eight deletions retain seven independent points, and the other seven retain eight. On 15 vertices the respective caps are 272 and 269, giving 13q≤275+8·272+7·269=4334. Hence q≤333. If s≥9 choose nine independent points. Every deletion retains at least eight of them, giving 13q≤275+15·269=4310 and q≤331. This settles s=9 and s=10. If s≥11 then q≤275+105−choose(s,2), since z's link omits every pair in an independent set. Hence q+s≤336 throughout that range.

The 15-point inputs are the E273/E274/E275 rooted catalogues in computations/prescribed-seventeen/mark14 and the complete proof of F(15,8)=269 in computations/prescribed-sixteen/single-centre-caps. Ordinary 16-point completeness is recorded in computations/sixteen/ordinary335-classes. The source catalogue is the Git blob referenced by verify.cjs. Run `node verify.cjs /path/to/math-work` from this directory. The finite enumeration is independent of the separate Lean compiler jobs.
