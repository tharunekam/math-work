# Exact sharpness of the whole signed Schur-cell palette

For every integer width T≥1 both universal bounds, 3T−2 unordered proper records and 2(3T−2) ordered proper records, are attained by a genuine finite ordinary B₃ donor. All occupied cells have positive indices. Each admissible signed output is realized by a separate three-site gadget, and the gadgets are vertex-disjoint. Consequently making the whole set of occupied grid indices sum-free may require exactly 3T−2 site deletions. This concerns all positive Schur triples in the unbounded index axis; the half-prefix support constraint in OptimalGlobalHalfPrefixDeletion is weaker and has a different deletion exponent.

## Construction and complete verification

The signed palette is I={1−T,…,2T−2}. For each t∈I pick residues a_t=min(max(t,0),T−1), b_t=max(t−a_t,0) and c_t=max(−t,0). All belong to [0,T−1] and a_t+b_t−c_t=t. Enumerate I by s=0,…,3T−3. Put u_t=8^(2s+1) and v_t=8^(2s+2). The three actual natural sites of gadget t are

    X_t=T u_t+a_t,   Y_t=T v_t+b_t,   Z_t=T(u_t+v_t)+c_t.

Their cell labels satisfy u_t+v_t=u_t+v_t, with the target label occupied by Z_t. The signed output X_t+Y_t−Z_t is t. All cell indices shown are distinct by their base-eight expansions. Every actual site exceeds 2T−2.

Consider any equality of two ordinary triple sums. The difference of the two residue sums has magnitude at most 3(T−1). The difference of the high parts is a multiple of 8T. Thus the residue sums are equal and the high marker sums are equal separately. At each exponent at most three unit markers are added per side, so base-eight uniqueness gives equality of the two coordinate totals at each gadget. For each t the signed differences in counts of X_t,Y_t,Z_t consequently have the form (h_t,h_t,−h_t). The total number of sites on each side is three, giving Σh_t=0. The six available slots and the disjoint site types give 3Σ|h_t|≤6. Either every h_t vanishes, or there are two distinct labels t,s with h_t=1 and h_s=−1 and all others zero. But the already separated residue equality forces

    0=Σ h_t(a_t+b_t−c_t)=t−s,

which excludes that latter case. Thus the two triples are the same multiset, including repeated sites. This proves B₃ in the ordinary integers for every T.

Among unordered proper records from this row, the planted triples already produce every value in I exactly once. Any additional record would have a duplicate signed value, contradicting exact B₃ signed readout. Equivalently one can inspect the base-eight index sums and find precisely the planted cell Schur triples. Therefore 3T−2 site deletions are necessary to hit their disjoint supports, and one deletion per gadget suffices. Both ordered orientations are distinct. The native-hole term is zero for these examples, so adding holes to the inequality preserves exact sharpness.

The independent integer checker constructs all donors at T=1,…,16, explicitly enumerates the 1,959,100 unordered ordinary triple sums over these cases, scans every ordered-by-site cell pair and verifies the entire signed output palette. At T=16 it checks 447,580 distinct ordinary sums from 138 sites, 46 unordered cell-Schur records and 92 ordered records. The largest site uses 281 binary bits. The universal donor proof is at present mathematical and the check is an exact finite regression. It does not establish the unrestricted density claim.
