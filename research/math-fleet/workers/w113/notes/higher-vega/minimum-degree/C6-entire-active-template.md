# The whole regular 16-site active template and all four signed parameter domains

For the 44-edge template and its two-sign physical reduction, see C6-all-active-low-outer-mass.md at d155596af99f113a91cd78779ea2f3a166b8d79b. The affine parameters there give an unordered half of energy at most **17/900** on their entire nonnegative domains. This removes the earlier cap u+v≤14/25 on those domains. The largest polarized coefficient in the stronger packet is 4177/221184. In particular, a graph of minimum degree at least n/3 mapping surjectively to this 16-vertex host satisfies this strict sparse-half bound, as does every fully supported weighted host of minimum weighted degree 1/3.

The theorem also applies when the original nine-class analysis assigns every internal vertex to at most one nonisolated side of either pair, all four row/column marginals are positive, both pairs have edges and the six landmark rows give the stated class masses. The two-sign reduction proved these hypotheses, for example, under T>J and T+D+min(t1,t2)>2J. The claim for nonsurjective images here covers all distributions with the displayed parameter representation. Deleted fibers outside those domains can instead be tested on their actual support.

## Five initial tetrahedra

Use the scaled variables of the low-outer-mass note. The factor 6 scales the total mass to 6 and the target half mass to 3. The normalized 16-vector in all four charts is
(P,Q,Q,P,T−u+d−m,c−d+m,m,Q−m,u−c,u,v,v−d,u,v,c,d),
where T=1−(c+d)/2, P=T−u+c and Q=T−v+d.

The following table gives all domain vertices in the three free coordinates. O is (0,0,0).

| Domain and free variables | Nonredundant inequalities | Vertices |
|---|---|---|
| A1 (e,c,d), u=v=e, m=0 | 0≤d≤c≤e, 2e+c−d≤2 | O, (1,0,0), (1,1,1), (2/3,2/3,0) |
| A2 (u,v,c), d=m=0 | 0≤v≤u, 0≤c≤u, 2u+c≤2 | O, (1,0,0), (1,1,0), (2/3,0,2/3), (2/3,2/3,2/3) |
| B1 (e,c,m), u=v=e, c=d | 0≤c≤e, 0≤m≤1−e | O, (0,0,1), (1,0,0), (1,1,0) |
| B2 (u,v,m), c=u−v, d=0 | 0≤v≤u, 0≤m, 3u−v+2m≤2 | O, (0,0,1), (1,1,0), (2/3,0,0) |

These inequalities follow simply from sign order and nonnegativity of the 16 coordinates. For A1 the barycentric weights on its last three vertices are e−c, d and 3(c−d)/2. The weight at O is 1−e−(c−d)/2. For B1 they are m, e−c and c. For B2 they are m, v and 3(u−v)/2. A2 has the base triangle 0≤c≤u, u+c/2≤1, with the interval 0≤v≤u over it. Its far face is a quadrilateral; the two tetrahedra obtained by cutting that face on a diagonal both have apex O. Together these are the five initial tetrahedra. The independent verifier records their exact vertex order and reconstructs all their directed bisections.

## Every fully positive minimum-degree weight is in B1

Four six-vertex subsets of the original 16-site numbering are
{0,1,2,3,5,6}, {0,1,2,3,4,7}, {8,9,10,11,12,13}, {9,10,12,13,14,15}.
Every host vertex has exactly two neighbors in each subset. The sum of weighted degrees over each subset is therefore 2 at total normalized mass one. The four subsets cover all sites. If each site has degree at least 1/3, every one of those degrees is exactly 1/3. This holds for the image weighting whenever a finite graph with δ≥n/3 maps onto the full host, even if its physical bipartite links omit allowed edges.

The adjacency matrix has a 13-by-13 integer minor of determinant −4, checked by exact fraction-free elimination. All four indicated six-set indicators have neighbor sum 2 and total mass 6. Their affine hull has dimension three: for each of the four sets there is a site belonging to that set alone. The rank bound proves they span the whole affine solution set. A nonnegative member has nonnegative coefficients, since those four unique sites read the individual coefficients, and their sum is one by normalization. Thus the nonnegative regular solution set is precisely the convex hull of those four six-set weights, which is B1 under the parametrization above. The ordinary half follows by the standard two-coordinate rounding whenever the original weights are equal.

## Reproducible arithmetic

Run `node verify_c6_four_domains.js` next to `c6-active-all-chart-policies.json`. The verifier uses exact BigInt rational operations. It checks the 44 original edges, absence of triangles, the four exact neighborhood-count identities, the decisive adjacency minor, and the complete subdivision of every root. In each leaf it reconstructs the physical capacities from the original domain parameters, checks 0≤selected≤capacity and the exact selected mass, and evaluates every unordered polarized cost on the true edge set. Convex interpolation gives a feasible half throughout each closed simplex.

The certificate contains 3,298 edge bisections, 3,303 final simplices, 1,008 distinct capacity vectors, 1,766 indexed selectors and 33,030 independently evaluated polarized controls. Its SHA-256 is 998e8d32d0789403b58b8b93572e0255221283afe392ffc5b0da50311c684423. The actual rational-control stream hashes to 18c6e249a3364e26d7011c62438f8e0a32b624246667d433d5bae5aefa2850b0.
