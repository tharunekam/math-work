# Global coefficient avoidance with chart-dependent coordinates

Status: paper reduction and staged Lean source, not kernel accepted.
Dependencies: W863JetGraph.lean blob f03fe29a483514666a3d30e4fb005f2b6b161789; W863LowerDimensionalImage.lean blob 3b36f5133271a8954861812a9caea2041ad48e5c.

Fix d,m and a countable atlas. Chart a has open U_a in C^d, graph coordinates f_a and derivative entries D_a. Its singular jets are exactly the image of J_a(z,b)=jetParam(z,f_a(z),D_a(z),b), by factorization. The domain U_a x C^m has complex dimension d+m. Write T_a for the differentiable local-to-global coefficient map and L_a for its right inverse, T_a L_a=id. For reordered section coefficients both are coordinate permutations, hence complex-linear and real differentiable.

The maps T_a o J_a are jointly real differentiable on U_a x C^m. Their countable union misses a global coefficient vector y by the staged product-chart avoidance lemma. If L_a y had a singular jet at z, factorization would give b with J_a(z,b)=L_a y and hence T_a J_a(z,b)=y, contradiction. No common pivot choice or measure-change formula is needed.

For actual very ample sections in a finite basis of N=d+m+1 sections, choose a nonzero frame section at each point and d independent affine ratios as graph coordinates. Multiplying the local section expression by a nowhere-zero differentiable frame factor preserves simultaneous value-zero and derivative-zero by the product rule. A finite-coordinate permutation sends the frame coefficient to the constant slot, pivot coefficients to the slope slots, and remaining coefficients to the free slots. The actual atlas, immersion/graph construction, frame comparison, holomorphic regularity and second-countable refinement still require formalization. If a nonempty space is covered by the charts, avoidance rules out the zero vector automatically. Empty manifold can be handled separately.

Compile all three staged modules together before counting any declaration. This is not a proof of registered H1 or H2. Active checker inputs unchanged.
