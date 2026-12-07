# Consecutive dilations of actual source differences

Let A be an ordinary B₃ subset of the integers, possibly infinite. Let F⊂A have n sites and write D(F) and D(A) for their strictly positive differences. For s>0 define

    C_s(F,A) = #{d∈D(F) : s d∈D(A) and (s+1)d∈D(A)} .

For every s, every F and every unrestricted ambient extension A,

    C_s(F,A) ≤ 8 n^(4/3).

For every irrational s the count vanishes. For s=p/q>0 in lowest terms the count vanishes exactly as a universal assertion when p+q≤3. For every other fixed positive rational s there exist arbitrarily large actual finite integer examples with C_s(F,A)≥2^(−4/3)n^(4/3). The same examples can be enlarged to infinite ordinary B₃ sets by repeatedly adjoining sites greater than three times the current diameter plus a sufficiently large translation. The sharpness construction treats F as a finite subrow and does not require a cubic diameter bound.

## The signed path upper bound

Take a genuine source gap d=y−x>0. If its two claimed multiples are native, the ordinary B₃ Schur-chain law says the true ambient edges for d and sd concatenate. More explicitly, if b−a=sd and v−u=(1+s)d, the equality y+b+u=x+a+v identifies the three-site multisets. The three directed edges (x,y),(a,b),(v,u) form a directed three-cycle. Thus either y=a and b=(1+s)y−s x, or b=x and a=(1+s)x−s y. Conversely either of these two possible third sites in A supplies both multiples. B₃ implies Sidon uniqueness, so distinct unordered source pairs have distinct positive gaps. If s=1 the implied three-term progression is disallowed.

Make a bipartite graph with a left and right copy of F. Keep (x,y), x≠y, when z(x,y)=(1+s)y−s x belongs to A. Every successful undirected source pair supplies at least one edge. The edge labels z are distinct among edges incident to any single vertex. In fact a simple three-edge path from left x to right y, with successive labels u,v,w, satisfies

    u−v+w=(1+s)y−s x,       v≠u,w.

For any fixed right hand side and any two such paths, cross-multiplication of the signed equality into a triple-sum equality shows that the negative vertex v and the unordered pair {u,w} are uniquely determined. Specifically v occurs in the opposite path's negative slot because it equals neither u nor w. Given the ordered labels and initial vertex, consecutive vertices are recovered by inverting the nonzero linear coefficients. Thus for each ordered endpoint pair there are at most two simple length-three paths. This is the affine-sum instance of the worker's SumIncidencePaths argument.

If the graph has e≥8n edges, successively remove vertices of current degree less than e/(4n). At least e/2 edges remain, and both ends of each remaining edge have degree at least e/(4n). Its two available outer path vertices have at least e/(8n) choices each. The bipartition makes these choices a simple path, and selecting the middle edge counts each left-to-right path once. Hence

    e³/(128 n²) ≤ 2 n².

If e<8n the claimed bound already holds, and in the other case the displayed inequality is stronger. The proof uses all ambient sites for the third vertex and places no diameter condition on F or A.

For s irrational a nonzero integer d cannot make sd integral. For p+q≤3, the three-point shape itself fails B₃. Indeed its sites, after a translation and scaling, are 0,q,p+q, and (p+q)q copies in the numerical identity arise from the equality between p+q copies of q and q copies of p+q padded by p zeros. Both sides use at most three terms.

## Ordinary integer sharpness at every remaining rational

Fix coprime p,q>0 with p+q≥4. Start from any finite simple bipartite graph H=(U,V,E) of girth at least eight. Use distinct formal basis elements U_i,V_j and let the original source consist of qU_i,qV_j. For each edge ij adjoin the site Z_ij=(p+q)V_j−pU_i. Take the integer basis elements to be successive powers of an integer B>12(p+q), with all the V_j above every U_i. All sites and old differences q(V_j−U_i) are positive. Each such old difference gives the required two native multiples via Z_ij. All equalities involving at most three sites per side can be read coordinatewise: coefficient imbalances are bounded in absolute value by 6(p+q)<B−1.

We check ordinary B₃ for the union. In a prospective equality of three terms per side write t_+,t_- for the counts of new sites, and let Δ denote left minus right. Summing the V-coordinates gives q Δ(original V-count)+(p+q)Δt=0. Coprimality makes p+q divide the difference of the original V-counts. Its size is ≤3, so both differences vanish. Set t=t_+=t_-. At any V-coordinate the same calculation shows both the original multiplicity and the new edge-degree at that V agree. At a U-coordinate the equation is q Δ(original multiplicity)=p Δ(new degree). A nonzero difference would require at least p original sites on a side and at least q new sites on a side, since |Δ(original multiplicity)|≥p and |Δ(new degree)|≥q. Each side has t new and 3−t original sites, so p+q≤3, impossible. All original multiplicities and both sets of new edge marginals therefore agree. Cancel common edges. If any new terms remain, the two residual edge multisets give an alternating circulation of length at most six; following it supplies a simple cycle of length at most six. This contradicts girth≥8. The sites obtained are an actual ordinary integer B₃ set, including all repeated summands.

For completeness there is an elementary graph with n=2l³ original sites and l⁴ edges for every prime l. The two vertex parts are triples (x,y,z) and (u,v,w) over F_l. Join when y+v=ux and z+w=ux². There are l choices of u at each left vertex. Two distinct left vertices sharing a right vertex have different x coordinates and determine that right vertex uniquely via u=(y−y')/(x−x'). Thus there is no four-cycle. For a six-cycle the three line vertices have pairwise distinct x_1,x_2,x_3. The three shared point abscissas u_12,u_23,u_31 obey Σ_cyclic u_ij(x_i−x_j)=Σ_cyclic u_ij(x_i²−x_j²)=0. The two coefficient rows have rank two: each first-row difference is nonzero and the componentwise row ratios are x_i+x_j, which are distinct. Their nullspace is the span of (1,1,1). All u_ij coincide, and then the common right vertices coincide as well, contradicting a simple six-cycle. The girth claim also holds when l=2, where there is no triple of distinct abscissas. Therefore each of the l⁴ source edges succeeds, proving the lower estimate at a fixed ratio for arbitrarily large n.

For any F the simultaneous success probability among its unordered native pairs is O(n^(−2/3)). In particular the two separate adjacent multipliers obey e_s(F)+e_(s+1)(F)≤binom(n,2)+8n^(4/3), where e_t(F) counts native images of all source pairs in F. This rate uses the genuine-source hypothesis F⊂A. NativeScaleExactMantel.md allows general test positions and constrains the three separate graph densities there.