# Deciding which labelled pair distances can move

For n≥7 the necessary common-axis description from the single-distance classification is also sufficient. Take the graph of occurrences of a candidate squared length d on the original labelled sites.

* If d occurs only on UV, all n−2 other sites must be on one line L and both endpoints must be off L. Reflecting U in L preserves every frozen pair. It changes the square UV by four times the product of their original signed heights, which is nonzero. The reflected realization is injective exactly when the reflection of U differs from V. If it equals V, the unique candidate alternative has square zero, so no injective alternative exists.
* If d occurs on exactly CU and CV, all n−3 other sites must be on one line L. The centre C and both leaves must be off L, and U,V must have the same signed height. Reflect C in L, fixing the leaves and all axis sites. Both marked squares change by the same nonzero amount. The reflected centre cannot land on the axis. It cannot land on either leaf either, since its two new ranges to the distinct leaves are equal. The construction is therefore injective.
* All other incidence patterns keep d fixed when all other pair distances are prescribed.

The line, when required, is determined by the prescribed axis sites. This gives a geometric decision procedure for existence of an alternative and returns it constructively by one reflection. A new squared value may agree with one of the original frozen squared values; the criterion permits that case.

For the field question, choose two frozen axis sites as anchors with common positive squared scale s. In their normalized coordinates write a marked pair as (x,u),(y,v). Subtracting the two anchor squared ranges gives x,y∈F, and their individual squared ranges give u²,v²∈F. Set H=u²v² and B=s((x−y)²+u²+v²). Then

    d = B−2suv,    d′ = B+2suv,    (d−B)²=4s²H.

Consequently d lies outside F exactly when H is not a square in F. Indeed a root t∈F of t²=H must be either uv or −uv as real numbers, and both signs belong to F together. Conversely uv∈F itself gives a square root. If the square class is nontrivial, the displayed monic quadratic is irreducible over F and the full squared-distance field is F(√H), of degree exactly two. If it is trivial, a geometric alternative can still exist, as happens for nonzero rational heights and abscissae. The square test uses only frozen measurements: s,x,y,u²,v² all have explicit two-anchor formulas over F.

For arbitrary n≥7 a candidate outside the field of the others must pass the geometric criterion, by the actual conjugate realization from the seven-site proof. At most one site-pair class needs the square test after applying the uniqueness theorem.
