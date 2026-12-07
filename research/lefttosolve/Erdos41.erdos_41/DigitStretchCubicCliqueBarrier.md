# The signed diameter bound alone cannot force positive-density cubic-increment cliques

For a natural n with base-13 digits e_r, write g(n)=Σ e_r·2197^r and a(n)=(61g(n)+n)/2. Since 13 and 2197 are both odd, g(n)≡n modulo 2. Thus a is integer-valued.

Carrying thirteen units of weight 2197^r to weight 2197^(r+1) increases value. Hence g(x+y)≥g(x)+g(y). Also 183g(d)≥d³. To see the latter, write d=eM+t with M a power of 13, 1≤e≤12 and 0≤t<M. Induct on the leading digit position and use (eM+t)³−t³≤(e³+3e²+3e)M³≤183eM³. As a result, for every x<y with d=y−x,

    6(a(y)−a(x)) = 183(g(y)−g(x))+3d ≥ d³+3d.

Yet any set of ranks in [0,13^m) with a(y)−a(x)>(y−x)³ for every ordered pair has at most 7^m members. Consider an aligned parent block of 13H sites, H=13^r, with child labels 0,…,12. For vertices in labels u<v write δ=v−u. The high digits outside the parent cancel. The low H-site digit block has oscillation (H³−1)/183, since 183=(2197−1)/12. Therefore 6(a(y)−a(x))≤(183δ+1)H³−1+3d. If δ≥7, then 6(δ−1)³≥183δ+15, first at δ=7 and with increasing gap thereafter. For H≥13, d≥(δ−1)H+1 and 3d<39H≤14H³, so d³>a(y)−a(x). For H=1 the increment equals 31δ and the same nonedge conclusion follows. Every clique's occupied child labels thus span at most six steps, and at most seven of them can be nonempty. Induction gives the claimed 7^m bound. The cardinality exponent log(7)/log(13)≈0.759 excludes linear growth from the signed diameter inequality alone.

The first thirteen outputs are 0,31,62,…,372; the row fails B₃ immediately. The example concerns the input hypothesis of the fifteen-cell abstract lemma. The attached all-pairs integer replay checks every pair through 2,197 sites for both strict diameter spread and the leading-digit separation result.
