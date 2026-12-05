# Projective residues obstruct representations of a Lobachevsky space

Suppose a finite rank-four candidate admits a rank-preserving representation in projective space over a commutative field K. Let k be its line size, m its plane size, s=(m−1)/(k−1) the number of lines in a plane through a point, and t=(v−k)/(m−k) the number of planes through a line. In the Lobachevsky case k≥3 and s≥k+2.

**If t=s, no such representation exists.** In particular, this excludes (v,k,m)=(183,3,21), (820,4,52) and the entire analogous family, over every commutative field. The geometric argument concerns representations. For k=3, Doyen–Hubaut, Bruck–Ryser and Huybrechts also exclude the entire locally projective branch as an abstract incidence structure, as detailed in LocallyProjectiveTriples.md.

## The contraction at a point

For each source point O, project the remaining points from O into the plane of directions in PG(3,K). Distinct directions correspond to distinct source lines through O. Planes through O give blocks of s directions. Every two directions determine exactly one such block. Each direction belongs to t blocks. The resulting finite linear space has r=1+t(s−1) points. When t=s, put h=s−1. There are then r=h²+h+1 points, each line has h+1 points, and each point is on h+1 lines. This is a projective plane of order h. For example, a line and all lines intersecting it already account for all r lines of this symmetric design. Rank preservation places it as a projective subplane in the ambient plane of directions.

In a projective plane over a field, a finite projective subplane of order h is projectively equivalent to the standard subplane over the subfield F with h elements. This follows by normalizing a projective frame of the subplane and using the addition and multiplication constructions in the coordinatization theorem. A commutative field has at most one such finite subfield, since its elements are precisely the roots of X^h−X. Thus all the residue fields are the same F. In particular, if a subplane contains the three coordinate points it is a diagonal image of PG(2,F). Indeed choose F-rational representatives of the preimages of these three points as a source basis for a projectivity to the given subplane.

See the description of [subplanes of a Desarguesian plane](https://cris.vub.be/ws/portalfiles/portal/30505651/5717_16831_2_PB.pdf).

## Descent from the directions to the points

Choose coordinates O=e₀ so its entire direction set is PG(2,F). Choose source points A₁,A₂,A₃ projecting to the three coordinate directions e₁,e₂,e₃. Replacing each basis vector by its chosen representative modulo the e₀ coordinate puts Aᵢ=eᵢ while preserving the direction coordinates at O. On each ray OAᵢ choose its third point Bᵢ=βᵢe₀+eᵢ, where βᵢ is nonzero. The number k≥3 guarantees these points.

At Aᵢ, write {j,l} for the other two indices from 1,2,3. Its projected subplane contains the coordinate directions given by O,Aⱼ,Aₗ. Relative to this ordered basis, it has the form diag(d₀,dⱼ,dₗ)PG(2,F) for nonzero scalars in K. The O-direction eⱼ+eₗ is present, so some source point has the coordinates λe₀+eⱼ+eₗ. Seen from Aᵢ this gives the direction (λ,1,1). Hence dⱼ/dₗ belongs to F. The directions from Aᵢ to Bⱼ and Bₗ have coordinates (βⱼ,1,0) and (βₗ,0,1). Consequently βⱼ dⱼ/d₀ and βₗ dₗ/d₀ belong to F. The three relations imply βⱼ/βₗ belongs to F.

Applying this at i=1,2,3 shows that all three βᵢ are proportional by factors in F. Scale e₀ once so every βᵢ belongs to F. At each Aᵢ, the relations with βⱼ and βₗ now put both dⱼ/d₀ and dₗ/d₀ in F. Thus the entire direction set at each Aᵢ is the standard F-rational projective plane in its displayed basis.

Any other source point can be written as λe₀+x₁e₁+x₂e₂+x₃e₃ where (x₁,x₂,x₃) is a nonzero triple over F, by the direction assertion at O. Choose i such that at least one of xⱼ,xₗ is nonzero. Projection from Aᵢ gives the F-rational direction (λ,xⱼ,xₗ). Its ratio to a nonzero known F-coordinate forces λ to belong to F. Thus every source point belongs to the same PG(3,F), of order h.

## External lines give the contradiction

In PG(3,h) there are h²+h+1 lines through each point. At a represented point these are all source lines, since its direction set has precisely that cardinality. Every ambient line therefore meets the point set in 0 or k points. Likewise every ambient plane through a represented point contains h+1 incident secants and therefore contains exactly m=(k−1)(h+1)+1 source points. The total number of source points is v=(k−1)(h²+h+1)+1.

There is an exterior point since k<h+1. At such a point, the number of secants is v/k, less than h²+h+1 because v=(k−1)(h²+h+1)+1. Hence an exterior ambient line exists. The ambient planes containing this line partition the source points into classes of size 0 or m, so m divides v. But v=hm+k−h, with 0<h−k<m by the Lobachevsky inequality. This is a contradiction.

## The bundle theorem gives an abstract obstruction

A bundle-theorem violation consists of four lines with no three coplanar, for which five of the six pairs are coplanar and the remaining pair is not. A projective subgeometry necessarily satisfies the bundle theorem. Kahn's embedding theorem for a three-dimensional locally projective geometry that satisfies it gives an embedding in a projective space for which the residue at each source point equals the full ambient residue. This required equality of residues is explicit in section 3.9 of the source below.

If t=s, each residue in the present problem is a projective plane of order h. Thus if the bundle theorem held, the ambient space in Kahn's theorem would have dimension three and order h. The residue equality already gives every line through a represented point and all h+1 directions of every occupied ambient plane. The external-line count above applies immediately. This gives a purely incidence-theoretic conclusion. Every abstract balanced Lobachevsky candidate with t=s must have a bundle-theorem violation. It also rules out representations in projective spaces over division rings. The coordinate argument in the earlier sections gives a direct alternative under the commutative-field hypothesis.

See [The fundamental theorem for locally projective geometries, sections 3.8–3.10](https://doi.org/10.1007/s10711-025-01066-7) and J. Kahn, *Locally projective-planar lattices which satisfy the bundle theorem*, Math. Z. 175 (1980), 219–247.
