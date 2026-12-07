# Global incidence budget after a positive proportion of Singer sites are deleted

Let A be a chosen m-site Singer seed with v=(q+1)(q²+1), m=q+1. Use integer dilation d≥1, arbitrary translation or reflection, and retain at least m−r sites for r≤ηm, where η=1/10000. If an ordinary B₃ set X contains those retained sites, then **uniformly over all intervals I**,
```
|X ∩ I| ≤ C [m + N + (rN)^(2/3)],     N=d ceil(length(I)/(d v)).
```
Here C is absolute. The improvement over treating each window independently comes from the same deleted labels being reused at many locations in one Sidon/B₃ extension.

For d=1 this gives an O(m^(−1/6)) normalized counting trough somewhere at height comparable to m^(7/2), independent of the number of missing sites up to ηm. When r≤√m, the stronger O(m^(−1/3)) trough at height m⁴ survives. Infinitely many such near-complete copies imply zero lower cubic density, even when d=o(m). More generally it suffices that d=o(m^(3/2)) and r²d=o(m³). In particular the asymptotic fraction that an arbitrary positive-lower-cubic-density B₃ set must omit is bounded below by an absolute positive constant, independently of its density constant, at all these fixed or sublinear dilations.

## Graph on missing labels and physical translation groups

Divide I into at most ceil(length(I)/(dv)) windows and take the d residue classes separately. The [local classification](SingerUniversalLocalExtensionBound.md) remains applicable after dividing same-residue differences by d. Every one of the N resulting parts either contains at most the absolute K fresh sites or lies in a single signed modular chart translate. In the latter case split its sites by actual offset relative to the original unscaled lift: a modular translate yields at most three integer offsets, since each divided window has width <v and the lift has width <2v. The sites in one such group have the form t+σd·a, where t is fixed for that group, σ=±1 and a ranges over distinct original labels. At most one of these a can come from the retained seed; two would make a repeated pair sum using two fresh sites. Delete this one for counting, charging at most 3N more sites. All other labels in the groups belong to the same set of at most r missing labels.

Work with each orientation separately. On the left put the r missing labels; on the right put the H≤3N groups for this orientation. Join a to a group t when its original label gives a fresh site there. Every edge corresponds to a distinct actual site of X, since the groups were obtained by partitioning the fresh sites. The graph contains no cycle of length four or six: the alternating sum of the actual sites from a cycle is zero because all group offsets and all signed label terms cancel. The edge sites are distinct, contradicting Sidon or B₃, respectively. Distinct group vertices need not have different numerical offsets for this cancellation.

For completeness, any bipartite graph with r,H positive vertices and no 4- or 6-cycle has at most 8(r+H)+6(rH)^(2/3) edges. If E>8(r+H), iteratively discard any left vertex of current degree <E/(4r), or right vertex of degree <E/(4H), using the original E in these thresholds. At least E/2 edges survive. Each such middle edge belongs to at least (E/(8r))(E/(8H)) nonbacktracking paths of length three, counted from left to right. Two different paths between the same endpoints give a 4- or 6-cycle, so there are at most rH paths. This proves E³≤128(rH)² and the bound. Empty vertex classes pose no problem. Summing the two orientations and adding the initial retained sites and the O(N) discarded sites yields the asserted inequality. The related additive path uniqueness argument in `finite-packing/SumIncidencePaths.lean` uses the same alternating-three-sum mechanism.

## Physical horizons and cubic prices

Take S=max(d,s) with s=min(m,m^(3/2)/max(1,r)), so s≥√m, and take an interval of physical length Sv. Then N≤2S. Its normalized count is bounded by an absolute multiple of
```
S^(−1/3) + S^(2/3)/m + r^(2/3) S^(1/3)/m.
```
If S=s, the numerator count is O(m) and the normalized count is O(s^(−1/3)). If S=d≥s the expression tends to zero under d=o(m^(3/2)) and r²d=o(m³). The latter conditions always hold for d=o(m) and r≤ηm. Use intervals starting at zero for a counting-function trough. The same estimates hold for all interval placements. For d=1 one can instead take S=√m for every allowed r, giving height ∼m^(7/2) with O(m) sites, and therefore an Ω(√m) cubic-price lower bound at some rank O(m). With r≤√m take S=m.
