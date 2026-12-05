# Missing-ridge counts on the original vertices

Let `p` denote the size of a face, `n` the dimension of the complex and `k=m−n`. The signed chains, integral acyclicity, dimension and extension relation below use the registered definitions.

## The three-block lower-skeleton bound

Suppose an inclusion-maximal acyclic extension of the original dimension is missing a p-face, with 2≤p≤n, at least two exterior vertices, and every vertex present. If all (p−1)-faces are present, the canonical odd-coface pairing and cost theorem give at least 3(m−p) missing p-faces. If a (p−1)-face is missing, maximality supplies two more distinct missing faces of that size by independent exterior vertices. The three distinct stars already contain at least 3(m−p) missing p-faces.

Apply this at `p=n−1`. Put `r=k+1` and complement the missing faces. The first `3r` colex r-sets are the r-subsets of `[r+2]` omitting at least one of its three greatest elements. Their i-fold shadow comprises every (r−i)-subset with the same omission property. Complementing inside `[r+2]` counts it as

`binom(r+2,i+2) − binom(r−1,i+2) = binom(r+1,i+1)+binom(r,i+1)+binom(r−1,i+1).`

Kruskal–Katona bounds the shadow of every uniform family with at least 3r members by this value. Every n-face above a missing (n−1)-face is missing. Every (n+1)-face above it has at least three missing n-facets in the maximal extension, by free-pair maximality. Both counts are bounded above by the corresponding initial counts.

Consequently, for n≥3, the original vertex, dimension, complex, and integral acyclicity hypotheses suffice to obtain an acyclic extension containing all (n−1)-faces if either initial count falls strictly below its threshold. The ridge threshold is `(k+1)²+binom(k,2) = 1+3binom(k+1,2)`. The bad-coface threshold is `binom(k+2,3)+binom(k+1,3)+binom(k,3) = (k³+k)/2`. At k=4 the thresholds are 31 and 34. At k=10 they are 166 and 505. These are sufficient rank-specific conditions and the general H1 statement remains open.

[Three-density lemma](ThreeDensity.lean) · [Three-block shadow](ThreeBlockShadow.lean) · [Registered chain conclusion](ThreeBlockH1.lean)

## Components with a common lower face

Join missing p-faces that differ by one vertex. If each connected component has a common (p−2)-face, size and vertex support may vary freely between components. On a complete lower layer, a surviving stopping component with such a face F induces a graph on the exterior vertices. For any marked edge aj and vertex i, stopping forces one of ai or ij to be marked. Thus all edges crossing the class of nonneighbors of a (including a) are marked. They are missing ridges. The binary cochain on the (p−1)-faces F+i representing this cut detects a physical ridge and vanishes on old p-faces. The integral filling of the boundary of the detected ridge gives a contradiction after reduction modulo two.

The initial condition propagates to lower layers. The one-vertex enlargements of a missing lower face share a component. Two adjacent missing lower faces have a common enlargement. The upper component core lies in the intersection of all enlargements of every face in that lower group. Removing one core vertex gives the required core at the next rank. Apply the complete-lower-layer argument successively inside one maximal extension starting from the original vertices. The argument gives completion at any target `2≤p≤n`, including the registered conclusion for `p=n` and H1 at `p=n−1`. A single global core admits an exterior apex for its bad cofaces. The component formulation allows different cores across the whole original mesh.

[Binary cuts and the integral pairing](GraphCore.lean) · [Descent and original target-layer conclusion](GraphCoreLayers.lean)

## Local three-density bound

For a complex with complete (p−1)-layer, each nonempty subfamily of missing p-faces admits a physical coface with odd incidence in that subfamily, by testing its individual coordinates in the registered chain pairing. A stopping subfamily C must have at least 3(m−p) members. Unless an odd coface has exactly three members of C, its exterior cohorts cost at least three each, whence |C|≥3(m−p)+2. The triple is counted within the selected subfamily. Its existence need not be witnessed by the entire original missing family. This gives an extension with arbitrarily many separated components under the respective local size or triple-exclusion hypotheses.

[Localized incidence theorem and extension](StoppingIncidence.lean)

The [localized-incidence checker](https://github.com/tharunekam/math-work/actions/runs/47515891005) passed on source `9145d1de8cd3bcc17a2533c88c8fa50c116b20b6`. All four named incidence theorems and the exact integral Johnson-component equivalence use only `propext`, `Classical.choice` and `Quot.sound`. Artifact 15931534439 has SHA-256 `25adb3ad4a28b1e7202bf78f3d33d9114eb752020b686f074760ff3a33405be2`.

The [graph-core checker](https://github.com/tharunekam/math-work/actions/runs/47516122640) and the [complete layer-descent checker](https://github.com/tharunekam/math-work/actions/runs/47516395842) both passed at `3e649e3c25982fd78a1a59abadc8d523e4a90e85`. The integral cut detection, arbitrary-size component exclusion, graph-component extension, structural descent and original-mesh target-layer extension all use the three standard axioms. The full descent artifact 15932334184 has SHA-256 `cac0be14ff2dbd71b3b5785db4eb4fbe0ac74f4a1714f220c8e7ac96de03905c`. The independent graph-only artifact 15932638234 has SHA-256 `ab463058d3142ec4bee188f47122e73df5649ae91d6e7400e1d3aa1a521ac100`.

The [three-block H1 checker](https://github.com/tharunekam/math-work/actions/runs/47516943760) passed on source `b5efc22f00e466f6f539393497463827c2d59f24`. All twelve modules and twenty commands passed. Each of thirteen axiom audits returned the standard three. The [complete immutable receipt](../warm-cover-receipts/47516943760-1/r3-b5efc22f00e466f6f539393497463827c2d59f24/checker.zip) has SHA-256 `091b9e6a05094850ee60358750e6323abb67683b5b9031064404623dd22b3007`. The [isolated-component kernel](https://github.com/tharunekam/math-work/actions/runs/47517244502) accepted the three-density obstruction per component without any earlier complete-layer assumption at `4026a98d83132dee4610f3474531c7b3c853b9d5`. Its [raw receipt](../warm-cover-receipts/47517244502-1/r2-4026a98d83132dee4610f3474531c7b3c853b9d5/checker.zip) has SHA-256 `954a75ab998a327543f5de310ba13f0552c4fd9cd594351ed4fa5c5b14265ef9`. The [integrated pinned checker](https://github.com/tharunekam/math-work/actions/runs/47521890888) accepted `W112.ThreeDensityRoot.registered_at_three_density` at W112 `3380c87203eb7a2a1a2887320bddd5f383fe4c99`. All 26 modules and 40 commands passed. An independent audit matched all 25 requested declarations and found only the standard axioms. The [complete round-four receipt](../warm-cover-receipts/47521890888-1/r4-3380c87203eb7a2a1a2887320bddd5f383fe4c99/checker.zip) has SHA-256 `e8006e08bf534524e3298e4d6759e4822af0b3c5ba4203dbaa01e388bb946863`.
