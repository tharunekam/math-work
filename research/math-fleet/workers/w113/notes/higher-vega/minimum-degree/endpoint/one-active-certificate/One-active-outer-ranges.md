# The two outer mass ranges in the one-active six-landmark theorem

Use T,u,v,J,k,s from One-active-middle-certificate.md in the same directory. Here k=u−v≥0. If the opposite core pair X₁–X₂ is empty, apply the existing recentering into the cyclic family. The nonrecentered constraints give T,u,v≤1/6 and 2T+J≥1/3.

When s≤1/4, the latter inequality gives T≥1/12 and J≤1/6. If J+6k²>1/10, the complementary physical selector of 2e5f460ae4fc15168e7a4413440e5929f96174da satisfies
$
 E\le 1/36-J/12-k^2/2<1/36-1/120=7/360 .
$
For J+6k²≤1/10 we have J≤1/10<1/9 and T≥(1/3−J)/2>J. Also
$
 3J+k\le 3/10+k-18k^2\le 3/10+1/72<1/3 .
$
As v=(J−k)/2 and T≤1/6, this gives 1/3−T+v>2J. Both sides of the original perfect-matching chart are now fixed. The 16-site physical affine certificate at f75b4e7f6f1a4930496ee90a827bfe2fb34bc27c supplies E≤17/900<7/360. This proves the uniform low-range bound 7/360.

For s≥2/5 let r=1/2−s∈[0,1/10]. Select all A classes and any further r mass from X₁∪X₂. The passive pair has mass r+1/6−T. One added unit sees at most 1/6 of the selected outer classes. Bipartiteness bounds edges inside the added set by r²/4. Hence
$
 E\le r/6+r^2/4\le 23/1200 .
$

Together with the certificate at d2ee21692529adcc447cd065e6d6a9ef4686ce41 these bounds give uniform strictness for every permissible s, for either sign of h=1/3−s, in the nonrecentered one-active branch.

## A second middle-interval certificate gives a uniform 1/20000 gap

The same seven tetrahedra have a 264-leaf refinement with maximum **7352922972377/368640000000000**, about 0.0199460801117, strictly below 399/20000. Run `python verify_one_active.py one-active-uniform-gap.json` for the exact replay. This suffices for the complete nonrecentered one-active range since both outer bounds above are smaller.

The 78 mixture leaves use 237 rational policy weights, 948 feasible corner allocations, and 4,680 polarized graph controls. The 26 structural leaves are bounded by 17/900, the 100 complementary leaves by 2291/115200, the 58 active-endpoint leaves by 73373/3686400, and two passive-selector leaves by 457/23040.

The passive selector applies at J≥1/6. Take X₀,A₁,A₂ in full, then all of B₁ and exactly 1/6−u of B₂. The last quantity is feasible because u≤1/6 and J≥1/6. Potential unordered edges cost u(v+1/6−u)=u(1/6+J−2u). For u≥J/2 this quadratic is decreasing, since its derivative is at most 1/6−J≤0. Its value therefore does not exceed J/12. Under the normalized coordinates of the verifier this becomes (6J)/2, before dividing by the energy scaling factor 36.

The packet SHA256 is 36ea0163ce65e7d5908095975cea4d7ad7390bad7b1f5c8e5279b9db2511a0b4. Its verifier also accepts the original 168-leaf packet, reproducing that earlier receipt byte-for-byte. The separate tampering test rejects nine corrupted domain, tessellation, selector and guard fixtures.

