# Sparse halves for every rotation-invariant weighting of the Grötzsch graph

Let G be the Mycielskian of the 5-cycle. Give total mass A uniformly to the five original cycle vertices, total mass B uniformly to their five shadows, and the remaining mass 1−A−B to the apex. For all real A,B≥0 with A+B≤1, there is a half h, with 0≤h≤w and sum h=1/2, whose ordered edge energy satisfies

$$Q(h)=\sum_{uv\in E(G)}2h(u)h(v)\leq 1/25.$$

The constant is sharp. At A=1 the supported graph is the uniformly weighted 5-cycle. Moving mass between two nonsaturated coordinates while keeping their sum fixed makes Q an affine function, or a concave quadratic when the two vertices are adjacent. At least one endpoint of the feasible interval has energy no greater than the starting value. Iterating yields an extreme half which fills two cycle vertices at weight 1/5 and a third at 1/10. If the two full vertices are adjacent, their contribution is already 2/25. If they are nonadjacent, every other vertex is adjacent to at least one of them, giving at least 1/25. Equality occurs, for example, on full vertices 0 and 2 with half of vertex 3.

## Finite proof over real weights

Start with the mass triangle (0,0),(1,0),(0,1). Joining edge midpoints partitions any triangle into four closed triangles. The stored tree applies this operation six times, yielding nineteen triangles with nineteen distinct endpoints. Each terminal node records three eleven-coordinate integer half vectors. For a corner (a/d,b/d), the graph weight is proportional to (a,a,a,a,a,b,b,b,b,b,5(d−a−b)) with total W=5d. A corner half vector in the table has denominator 2W. The independent checker verifies its 11 capacity inequalities and its half mass, then checks the nine ordered polarized bounds for each triangle using arbitrary-precision integers. If hᵢ is a checked half at corner i, the affine combination h=Σᵢλᵢhᵢ stays feasible at w=Σᵢλᵢwᵢ. Bilinearity gives Q(h)=ΣᵢⱼλᵢλⱼQ(hᵢ,hⱼ)≤1/25 because the nonnegative coefficients sum to one. Adjacent triangles may use different witnesses at a common point.

Run `node verify.mjs` to replay all 57 corner and 171 polarized inequalities. Run `node generate.mjs` to reproduce the entire tree by enumerating extreme halves at each proposed endpoint and selecting compatible corner triples. Neither process needs network access or external packages. The source verification used ECMAScript V8. A successful Lean elaboration of this additional theorem has yet to be obtained.

## Relation to the registered Vega16 case

The 76 induced supports identified in the adjacent homomorphism classification retract onto G. Every one admits weights satisfying the strict linear registered conditions. For the actual maps, the eight-vertex Vega core has images in just two old vertices and two shadows, forming an induced four-vertex path. A rotation-invariant image would give the original core total at most 2(A+B)/5≤2/5, contrary to the registered strict core mass bound 1/2. Thus this explicit weighted theorem contributes zero additional heavy support cases under those retractions. Unrestricted asymmetric weightings on G are a distinct donor question.

Bispo, Mendonça, Mota and Parente reported 2024 sparse-half results for vertex deletions of Vega graphs, and Bispo's 2024 dissertation studies the broader problem. This packet provides an explicit small certificate for the indicated symmetry class and makes no priority claim for sparse-half existence. See LAWCG 2024 annals, page 42, https://www.lawcg.mat.br/lawcg24/LAWCG2024-annals.pdf#page=42, and DOI 10.11606/D.45.2024.tde-21082025-115625.
