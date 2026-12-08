# Quantitative stability for disjoint diameters with a small common spoke palette

Let P,Q be a diameter of length D in a finite planar set, and let k additional pairwise disjoint diameter segments have endpoints different from P,Q. Suppose every spoke from either pin to any of these 2k sites lies in one palette of at most k+e distances. If M_i is the displacement from the midpoint of PQ to the midpoint of the ith additional segment, then
```
       Σ_i |M_i|² ≤ (e/2) D².
```
Thus at most e/(2ε²) of the actual matched segments have their midpoint at distance at least εD from the pin midpoint, for ε>0 (when e=0 all coincide). No lower bound on the angles between the segments is needed.

Put P=(-D/2,0), Q=(D/2,0). Use the strict two-pin ordering from saturated-stars-common-midpoint.md on the k upper endpoints U and on V, the k central reflections of lower endpoints. Each family has k different ranges to either pin. Order each family by increasing abscissa, so the P-ranges increase and the Q-ranges decrease in both families.

**Squared ranges approximate position.** For two upper sites (x,y),(z,w) in the slab |x|,|z|≤D/2, put N=x²+y²-z²-w² and H=D(x−z). The two squared-range differences are N+H and N−H. Since y,w≥0, (y−w)²≤|y²−w²|. Further,
```
 (x−z)²+|x²−z²| = |x−z| (|x−z|+|x+z|) ≤ D |x−z| .
```
Consequently |u−v|²≤|N|+|H|≤|N+H|+|N−H|.

**Cost of matching two sorted subpalettes.** Let w_0<⋯<w_{p−1} be the squared common palette actually used; 0≤w_j≤D² and k≤p≤k+e. In any k-element increasing sublist, the ith entry has index between i and i+p−k. Two such sublists differ at position i by at most w_{i+p−k}−w_i. Summing leaves the last p−k entries minus the first p−k, at most eD². This computation also holds if p−k>k, since the middle terms can be added to both sides. Reversing the Q-range lists gives the same bound there. Therefore ∑|u_i−v_i|²≤2eD² at the common sorted indices.

**Recovery of the actual matching.** If σ matches an upper site u_i to the original lower site −v_{σ(i)}, then |u_i+v_{σ(i)}|=D. For every re-pairing of the lower sites those distances are at most D. The parallelogram identity gives
```
 Σ_i |u_i−v_{σ(i)}|²
 = 2 Σ_i(|u_i|²+|v_i|²) − kD²
 ≤ 2 Σ_i(|u_i|²+|v_i|²) − Σ_i |u_i+v_i|²
 = Σ_i |u_i−v_i|².
```
Since 2M_i=u_i−v_{σ(i)}, division by four proves the assertion. The proof also applies with an infinite ambient set once the site and distance hypotheses are imposed only on this finite marked subset.

**Exact extremizers on a matching.** In the specific case where the q selected diameters form an induced matching on their own 2q endpoints and q≥2, at least q distinct distances occur there, by the strictly increasing spokes from one pin. At equality each of the q−1 common non-diameter lengths saturates the star around one diameter; hence all 2q endpoints are on a common circle as antipodal pairs. On that circle every non-diameter distance graph has degree at most 2. Counting at each vertex gives degree exactly 2 for every such value. Thus every site has both neighbors at the shortest angular step; no closer neighbor in either direction is possible, so the polygon is regular. Conversely a regular 2q-gon has the stated induced matching and q distances. Without inducedness a regular (2q+1)-gon with a vertex deleted gives the same q distances; its diameter graph is a path with a perfect matching. This last classification is cited here only in its induced elementary direction; the broader Fishburn classification is already discussed in the W50 near-convex packet.