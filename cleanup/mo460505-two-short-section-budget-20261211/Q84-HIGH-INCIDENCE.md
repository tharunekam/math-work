# q=84 endpoint: mandatory high-point coverage and full-rank odd support

Conditional support to W102's regular ternary elementary-abelian translation model, common-host weight-21 reduction. Original model, construction and root ownership remain with W102 and earlier contributors. Pinned predecessor Q84-COLLISION-MOMENTS.md at 4543fdab93acb3e51c90e61fcc1f754c05586a8c. This does not prove the unrestricted catalog statement.

## Mandatory high-point coverage

At q=84,D=45 there are fifteen distinct projected planes, each with original multiplicity three. Let v(x) be the number of these fifteen planes through chart x, and let ell_P be the number of other planes meeting P in a projective line. Every other plane meets P in either one point or four. Counting incidences on P, which contains thirteen points, gives

    sum_{x in P} v(x) = 13 + (14-ell_P) + 4 ell_P = 27+3 ell_P.

Every P therefore contains some point with v(x)>=3: otherwise its incidence sum is at most 26. Write n_j for the total number of charts of multiplicity j. Counting incidences of all planes with those high points gives

    sum_{j>=3} j*n_j >= 15.

More precisely let a_P count the points on P with v=1 and let w_P=sum_{x in P, v(x)>=3}(v(x)-2). No point of P has v=0. Subtracting 26 gives the exact local identity

    w_P=1+3 ell_P+a_P.

Both statements are analytic and permit intersecting planes. The total surplus above the mandatory fifteen high incidences is precisely the sum, over planes, of the number of their high points minus one.

## Profile regression

In each of the 21 surviving arithmetic rows from Q84-COLLISION-MOMENTS.md, reconstruct the multiplicity histogram before residual allocation as n1=y_s+y_t, n2=84+x_s+x_t, n3=U, n0=121-n1-n2-n3. For each recorded residual (g_s,g_t,b,e), decrement n_b and increment n_(b+e). This is exactly v=b+e because every plane has multiplicity three. The resulting histograms satisfy sum n=121, sum j*n_j=195, sum choose(j,2)*n_j=105+3 ell, and sum over odd j of n_j=|O|. The new necessary bound rejects nine rows:

| (ell, |O|) | Before | After |
|---|---:|---:|
| (0,13) |13|6|
| (0,17) |2|1|
| (1,11) |3|2|
| (1,15) |2|2|
| (2,13) |1|1|
| Total |21|12|

There are eight remaining distinct (ell,|O|,multiplicity histogram) combinations, because some rows encode different defects with the same multiplicities. Histograms (n0,n1,...,n6):

- (0,13): (21,12,84,1,3,0,0) once; (23,8,84,5,1,0,0) once; (24,6,84,7,0,0,0) four times.
- (0,17): (21,12,83,4,0,1,0) once.
- (1,11): (24,6,86,4,0,1,0) twice.
- (1,15): (21,12,84,3,0,0,1) and (23,9,83,5,0,1,0) once each.
- (2,13): (23,9,84,4,0,0,1) once.

Local structure follows without enumeration. In the (1,15) histogram with exactly fifteen high incidences, each plane has exactly one high point, and both planes in the exceptional pair must contain the unique multiplicity-six point (w>=4). In the (1,11) histogram with seventeen high incidences, the two exceptional planes need w>=4. If either missed the unique multiplicity-five point it would require four multiplicity-three points, consuming at least three extra incidences, but only two are available. Thus each exceptional plane contains the multiplicity-five point and exactly one multiplicity-three point, and every other plane has exactly one high point. In both histograms the two exceptional planes have w=4 and consequently a_P=0. In the (2,13) histogram, if the two exceptional pairs share a plane, that plane has w>=7 and must contain the multiplicity-six point and at least three of the four multiplicity-three points. Exactly three extra incidences exist, so it has exactly those four high points; its two partners have only the multiplicity-six high point. Both exceptional intersection lines therefore pass through that point.

## Full rank of the remaining odd support

Use the dual annihilator lines and notation S,C of Q84-COLLISION-MOMENTS.md. O has odd cardinality. Write r for its representative rank. The lifted odd support T consists of the zero functional and the two representatives of each point of S; equivalently it is the inverse image of the odd-zero evaluation words of O under the linear evaluation map. Thus |T|=2|S|+1 is divisible by 3^(5-r). At ell=0 or 2 the collision patterns force |S|=60 or 56, respectively, and |T|=121 or 113. Neither is divisible by three, so r=5.

At ell=1 there is precisely one double point z, and |S|=58. The line moment identity gives Q(S)=zz^T, which is nonzero since z has a nonzero coordinate. Suppose r<=4 and let K be the kernel of the evaluation map; T is a union of K-cosets. In a coset a+K, summing yy^T, the constant term is |K| aa^T=0 in F3, and the linear terms vanish by summing each element with its negative. If dim K>=2, choose a basis of K and expand the quadratic term: a diagonal sum over a coordinate contains the factor 3^(dim K-1), hence zero in F3, and every cross-coordinate term vanishes since the sum of elements of F3 is zero. Thus every coset has zero moment. If dim K=1, with basis vector u, the quadratic term of each coset is 2uu^T. There are |T|/3=117/3=39 cosets, so again the total vanishes. But the moment of T is 2Q(S), because the zero functional contributes zero and changing a representative's sign preserves its outer product. This contradicts Q(S)=zz^T. Hence r=5 in all surviving ell=1 cases too.

This full-rank conclusion constrains the future finite search but is not an extra exclusion in the arithmetic table.

## Reproduction and Lean status

q84-high-incidence.mjs at 17c8ebf6f7307e8c44c2392e583fdd03695cc6d2, blob d45f5080cfc292f8484b019023ef6724f9f0fb9c, was executed before commit and again from immutable readback. Independent local Python combinations-with-replacement enumeration recovered exactly 164 original rows, 21 prior survivors, 12 new survivors, and the same eight histograms. No full geometric realization or Lean certificate of the earlier cover census is implied.

Q84HighIncidence.lean at 5d1607ceed08ab31405a5340748b2677352ffa4f, blob 4e4cd70a879446faef9482f89f484a364aa12562, formalizes the thirteen-point high-existence inequality, local surplus, exceptional-pair scalar bound, and full-rank cardinality for ell=0,2. Hosted exact-head workflow 49029421309 at 40b9dff7fb1903864e3faad60fce5f61d79653a5 was in progress at check; no acceptance or axiom claim. The complete projective incidence and ell=1 rank argument are not yet formalized. Independent owner review requested via existing PR812. No root filing, constructive reservation change, or self-review.

### Native replay repair

Run 49029421309, job 150809594759, failed after the exact JavaScript replay and dependency verification succeeded. The first three declarations reported only permitted axioms, but the rank declaration produced ten "No goals to be solved" errors (normalizing the contradictory divisibility hypothesis already closes the goal, before the target location), and its report contained sorryAx. No module acceptance is claimed. The source repair at c4e2cdc2bb9fd36247a98c8a61f7856d9e5055bb (blob 039d1b57fb256fa8b66dd1c30294fd31b7b490f9) separates the reflexive rank-five case from normalization of the contradictory divisibility hypothesis. Exact-head replay 49029692268 is in progress; acceptance and fresh axioms remain unconfirmed.
