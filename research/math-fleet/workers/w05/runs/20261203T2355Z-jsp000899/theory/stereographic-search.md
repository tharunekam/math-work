# Stereographic projections of three few-distance polyhedra

Every stereographic projection of the complete dodecahedral, icosidodecahedral, or truncated octahedral vertex set into a finite planar set with no three collinear determines at least half as many distances as vertices. The search covered all real projection poles, with the three vertex sets specified exactly in project_polyhedra.py and the output project_polyhedra.jsonl. Testing subsets or allowing deformation of the polyhedra requires another search.

Let vertices vᵢ satisfy |vᵢ|²=r and let o be any point on this sphere, distinct from the vertices. Up to a single global scale, the squared distance of the projected sites i,j is |vᵢ−vⱼ|²/(UᵢUⱼ), where Uᵢ=r−o·vᵢ. This follows by putting the pole on the vertical axis and writing the coordinates of stereographic projection from it. A triple of images is collinear precisely when o belongs to the plane of its three sphere vertices, because under inverse stereographic projection a line becomes a circle through the pole. Distinct sphere vertices cannot contain a collinear triple before projection.

At each pin i the inverse profiles Uⱼ/|vᵢ−vⱼ|² are linear forms in (1,o₁,o₂,o₃). All vertex coordinates and all coefficients lie in K=Q(√5). For a budget s=floor(n/2)−1, three successive collision tests on s+1 profiles distinct modulo the already forced relations suffice. The projective normalizations multiply by the conjugate of a nonzero pivot in Z[φ] and divide the resulting rational integer coefficients by their common factor. Both primitive projective coordinates and all sphere tests are exact. The code drops first- and second-stage collision normals whenever the corresponding plane already forbids a planar triple. In each of the three runs every retained rank-one and rank-two case forced a further independent collision. The annihilator of three independent K-normals yields one projective K-point, so this covers arbitrary real poles. Discard solutions at infinity, off the sphere or on a forbidden plane.

| Seed | Sites | Original chord lengths | Budget | Enumerated rank-two spans | Candidate poles on sphere | General-position poles among candidates |
|---|---:|---:|---:|---:|---:|---:|
| Dodecahedron | 20 | 5 | 9 | 359 | 7 | 0 |
| Icosidodecahedron | 30 | 8 | 14 | 2,859 | 8 | 0 |
| Truncated octahedron | 24 | 10 | 11 | 664 | 1 | 0 |

To reproduce, run `python research/theory/project_polyhedra.py`. Applying the algorithm to a new spherical seed requires its vertex coordinates in the implemented quadratic field and a common circumsphere. These projections supplied no counterexample to Erdős 1082(i).
