# Using the one-sided slope certificate between arbitrary aligned centers

Write D_h=ceil(15h/4)−5 for h≥7, and take D_3=7, D_4=8, D_5=15, D_6=19. Let two distinct real centers C₀,C₁≥B have C₁−C₀=dQ, where 0<d<2^l and l<s=log₂(B/Q). Factor d=2^v u with u odd and let L be the bit length of u, U=2^L, Q'=2^v Q. Thus UQ'≤2^l Q<B.

The signed-word certificate SLOPED_BRIDGE.md, using the absent-2B policy in ONE_SIDED_BRIDGE.md, produces disjoint exact masks P−N=u with N<U/2, P<3U/2. It designates one side whose cardinality (including optional leading terminal U) is at least that of its opponent, while certifying all rank and chain guards for the designated side in dimensions measured from U. In the present center comparison replace its two ordinary centers B and A by C₀ and C₁. All ordinary mask entries are less than B. The two payments C₀+PQ'=C₁+NQ' are distinct since only their own real centers are as large as B.

When the positive top U occurs, UQ'<B is a genuine smaller binary power. If adjoining it to {C₀} failed, the rank-one step lemma applies because 2UQ'≤B≤C₀, yielding an impossible rank-one ray. Thus the two-coin prefix {C₀,UQ'} is optimal. The absent-2B policy accounts for this pair in its prefix ranks. This is precisely the UQ'<B case in the archived one-sided bridge. Membership of 2B is irrelevant here.

For any subsequent q-th test of rank q≥3 the certificate demands local dimension at least D_q, so its actual dimension at B is at least s−l+D_q. Its start is at least B and at most the larger tested center plus (3/2)2^l Q. The local dimension can never exceed L≤l. If l<ceil(15h/4)−5, no guarded rank q≥h arises. Therefore known strictly lower corridors and global ranks one and two protect the entire designated side with reserve
(3/2)2^(l−s) + max{Γ_q(s−l+D_q): 3≤q<h and D_q≤l}.
Its distinct opponent is at most as long, contradicting unique optimality. Hence every d in this range is forbidden. The argument yields an aligned-window stage only when the lower corridors and remaining room are actually supplied.

Together with the original cyclic coding and the independently checked separated-longer-side lemma, there is also a deterministic all-difference bound l≤4h−9 with sufficient headroom s−l≥h+2: the cyclic coding gives at most floor(l/4)+2≤h−1, and on the separated selected side the q-th dimension is at least s−l+2q−2≥3q+1.
