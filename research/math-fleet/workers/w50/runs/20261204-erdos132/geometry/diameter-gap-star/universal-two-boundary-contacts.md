# Two contacts from every diameter endpoint at every shorter radius

Let A be a finite planar set and normalize its second distance to one. A site is ordinary if it is not incident to a diameter pair. For any diameter endpoint p and every 0<e<1, at most two ordinary unit-active sites are at distance e from p. This is uniform in the size of A, the diameter graph and the diameter ratio.

Let K be the intersection of all closed unit disks centered at sites of A. All ordinary sites lie in K, and every ordinary site with a unit mate lies on its boundary. Choose a diameter mate a of p and write R=|p−a|>1. For any defining center q≠p,

    (p−q)·(a−p) = (|q−a|²−R²−|p−q|²)/2 < 0,

since the closed radius-R disk about a contains every defining center. For any selected site y=p+ev, where v is a unit direction,

    2e v·(a−p) = e²+R²−|y−a|² ≥ e²+R²−1 > 0.

Hence all selected directions lie in the same open inward hemisphere. On the small circle, the directions forbidden by the disk centered at q form an open arc centered at (p−q)/|p−q|, if nonempty and proper. That center is in the opposite open hemisphere. Choose the angular interval between the extreme selected directions; this entire interval is in the inward hemisphere. If a disk constraint failed between its feasible extremes, its entire forbidden arc would fit strictly between them and contain its central direction there, which is impossible. An internal tangency is also situated exactly at this forbidden-arc center. External tangency allows at most one feasible direction. When q=p the disk constraint is strict at every candidate point because e<1. Thus every intermediate point satisfies every defining constraint strictly. No intermediate point can be a selected boundary site.

More generally it suffices that a support disk centered at a of radius R=|a−p| contains all defining centers; that every selected site is within r of a and on the boundary of an intersection of disks of common radius r; and that e>0, e≠r and e²+R²>r². The same proof applies word for word with r² on the right of the disk inequality. There is no need for the selected e-neighbors to realize the diameter of their common region or of any subset.

Taking r=R=D with the disks about all sites gives the prescribed-subdiameter degree-two bound among diameter endpoints. Taking r=R=1 gives two additional statements:

- An ordinary p with an ordinary unit mate a has at most two e-neighbors among all unit-active ordinary sites, since all of A lies in the unit disk about a.
- An ordinary p with any unit mate a has at most two e-neighbors among ordinary sites which have an ordinary unit mate. Use only the disks centered at ordinary sites. Each defining center is within one of a, and each selected site has an ordinary defining center.

The original two-star estimates used independent angular separation bounds for some defining centers. The supporting-disk identity here handles all of them simultaneously.
