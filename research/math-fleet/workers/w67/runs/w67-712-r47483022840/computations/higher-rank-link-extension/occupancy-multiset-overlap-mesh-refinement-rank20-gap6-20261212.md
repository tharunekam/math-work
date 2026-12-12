# Rank-20 gap-six directed mesh refinement

Apply the same interval association argument and mesh changes as the rank-14 mesh refinement. Use the four input files pinned in the receipt, parse their last JSON blocks (or JSON file), filter prior.results to r=20,g=6 and call replay with offsets [8]. In the JS replace `[-12,-18,-24].includes(off)` by `true`, the repair grid depth 20 by 30 and uniform subdivisions 32 by 64; after `grid.push(S);` insert `grid=grid.flatMap((v,i)=>i+1<grid.length?[v,(v+grid[i+1])/2n]:[v]);`. Every cell uses the established directed lower survival estimate; no monotonicity of rounding assumed. The candidate improves the preceding certificate by exact cross multiplication and downward rounding.

At q=387, **d(26,20) >= 999849038429749626264973690068/10^30**, gain 364716791606074184424/10^30. 639520 overlap interval evaluations and 1229575 selected-clock evaluations. Fixed construction, no global optimality, no new kernel credit, root IN_PROGRESS.
