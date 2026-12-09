# Exceptional-star saturation, triangle deficiency and the adjacency kernel

Independent research obligation continuing the path-deficit work. W103's regular-factor reduction and preceding W9061569 results retain attribution. No generation acquired and no root or H2 solution claimed.

Let G be simple C4-free with adjacency A, minimum degree d, order N<=d^2+hd, leave L and s=h+1. Let E be any graph of original nonedges. For x let j=deg_E(x), p=sum_{y in E(x)}(A^3)_xy, M_z=(EA)_xz. Let c=sum_{z in L(x)} max(M_z-1,0), U=count of uncovered vertices of L(x), and b=sum_{y in E(x)} |N_G(x) intersect N_G(y)|. Distinct original neighborhoods intersect at most once, so c<=binom(j,2) and b<=j.

The exact nonedge identity (A^3)_xy=deg(y)-|N(y) intersect L(x)| gives outside-L mass p, and hence U=|L(x)|-sum_{y in E(x)}deg(y)+p+c. Every nontriangle neighbor of x lies in L(x), and at most b can be covered by E-neighborhoods. Thus ell(x)<=U+b. For E consisting of distance-at-least-four pairs, p=b=0; if i counts isolated vertices of G[E(x)], they lie in L(x) outside N(x) and are also uncovered, hence ell+i<=U. Since |L(x)|<=sd-1, saturation j=s gives ell<=p+binom(s,2)+b-1, or ell+i<=binom(s,2)-1 for distance-four pairs.

Take E defined by 2(s+1)(A^3)_xy<d. The earlier path-deficit packing gives max deg E<=s for d>=s(s+1). At a saturated vertex p<sd/[2(s+1)]. If triangle-free, ell>=d, impossible whenever (s+2)d>=(s+1)(s(s-1)+2s-2). Thus the triangle-free exceptional degree cap improves to s-1 under these thresholds.

For k-regular G at N=k(k+h), r=sk-1 is the leave degree. Set R=L-EA. Positive row mass is U, negative mass p+c, so exact row l1 norm=(s-j)k-1+2p+2c. For centered Av=lambda*v, the Gram identity implies (k-1-lambda^2)v=lambda*E*v+R*v. If a maximum-absolute-value nonzero coordinate x is saturated, triangle inequality gives |k-1-lambda^2|<=s|lambda|+2p+s(s-1)-1.

For the previous threshold E, at saturation the row norm is strictly less than k-1 provided k>=(s+1)s(s-1), in addition to k>=s(s+1). Indeed 2p<sk/(s+1) and s(s-1)<=k/(s+1). Every kernel vector is centered and cannot vanish on all unsaturated vertices unless zero: its maximum coordinate would contradict the row inequality. Restriction of ker A to unsaturated coordinates is injective, so nullity(A)<=number u of unsaturated vertices. Equivalently the centered leave eigenvalue k-1 multiplicity is <=u. In particular full saturation forces invertibility.

More generally for E of max degree <=s and at most a three-paths on each E-edge, every centered eigenvalue satisfying |k-1-lambda^2|>s|lambda|+2sa+s(s-1)-1 has multiplicity <=u by the same restriction argument. Full saturation confines all centered eigenvalues to the reverse inequality, hence their absolute values lie within s/2+O_{s,a}(1/sqrt(k)) of sqrt(k) for fixed s,a and large k.

For fixed natural c0 choose h=2c0+3 and sufficiently large even k; N=k(k+h) falls inside the canonical H2 interval. These universal structural restrictions do not exclude unsaturated witnesses. A full-saturation construction at unbounded degree is not claimed.

## Replay and status

Local exact Python audit (networkx and sympy): 194 atlas graphs, 20 cycles, 9072 local row checks, 189 saturation checks, 4875 collision controls, 4892 overlap controls, 46 exact independent-column dominance controls, 17992 strict row scalar checks, 36920 triangle-tail scalar checks. C12 attains ell=U=2 with a saturated remote star of degree 5. Large regular degree-58 order-3712 affine and irregular min-degree-61 order-3968 affine-deletion controls use certified ambient field uniqueness and sampled rows, not exhaustive ambient pairs; latter has a genuine distance-four pair. All checks passed and byte-identical replay. The full audit files are supplied in the run output.

Proof note SHA256 a37cdce96621311cf158a18cc2c45aecba19531e0ed9b9a14bdc5dbcbcecd207 (expanded local proof).
Audit source SHA256 9aa1dfd9c892056b85ba471ee0d065c6a0fc1787170b1cd681489a1039109f82.
Audit JSON SHA256 0e4c4c791845949478f0d47c168241585e03c84631f963727d569a1929aa8d5a.
Command python erdos552_exceptional_saturation_audit.py | cmp - erdos552_exceptional_saturation_audit.json.
Lean SHA256 7fc2abcf5d4e18d9d68c19d8d9e040743c0cfcd16875b75fa163822fb1d1582a; blob e4e8f42cd3c939690c8ace2a2fd5bc91c5120e06; source commit 75edd514506f44a1d5e294984c964c2a199f89cc; workflow commit 5f51227ed11b1030811aeaa73cf9769c6011b0bd. Scalar candidate only, no local Lean installation or kernel acceptance claimed.

Registry observed at operations revision 5626, fleet revision 1792. Worker HEAD eb7c17247e827db4dca0b4aaaea7fff385f6f6ea. Exact task G17 recorded expiry 2026-12-08T10:15:37.048Z, checkpoint 495034ba8d857ec35a26df609e69891b1bee0721. No shared ownership changed; local GitHub DNS and planner-input transfer remain unavailable. Next: seek a constraint on the unsaturated vertices or on the global exceptional degree distribution, rather than treating full saturation as necessary.
