# A fourth stage for the finite R1 construction

For fixed d=2 and K=2 the R1 difference packing now reaches every horizon up to **2,946,410,802,716,112,900**. Its 27,685,665 marks have 94,640,399,778,544 distinct positive within-row differences. The earlier construction and its exact prefix and difference certificates are in RulerEpoch.md and RulerEpochReceipt.json.

## An unused class of differences

Write Q=27,511,871 for the earlier quadratic ruler's odd prime. All differences in the first 35 rows are below Q. For the subsequent ruler R(u)=2Qu+(u² mod Q), suppose the positive difference R(v)−R(u), 0≤u<v<Q, is divisible by Q. Then Q divides (v−u)(v+u), so v+u=Q. Their two square residues are equal. The difference equals 2Q(v−u), where v−u is odd. Consequently no earlier positive within-row difference is divisible by 4Q.

Retain rows 0 through 50. Replace the eleven singleton rows 51 through 61 with translated portions of one CRT ruler scaled by 4Q. The construction below leaves a mark at the beginning of every such row.

## The integer coordinates

Set S=4Q, p=163561, g=7 and H=2,946,410,802,716,112,900. For 0≤i<p−1, take the unique representative aᵢ in [0,p(p−1)) with aᵢ≡i mod (p−1) and aᵢ≡gⁱ mod p. The replay verifies that the powers of g run through all nonzero residues modulo p. This implies primality as well, since every nonzero residue is a unit. Distinct ordered labels give a unique directed difference modulo p(p−1): its residue modulo p−1 determines h=i−j, and gʲ(gʰ−1) determines j modulo p−1. This is Ruzsa's CRT ruler, as described in PhaseLift.md.

Partition the nonnegative integers, starting at 0, into eleven consecutive bins indexed by j=51,…,61, with respective lengths floor((min(H,2^(j+1)−1)−2^j)/S)+1. Put every aᵢ in its bin. Each bin contains at least one label, and together they contain the whole ruler. For each label a in bin j, with smallest label m, put a mark at 2^j+S(a−m). Within-row differences identify their original ordered labels; distinct bins use disjoint labels. Every new difference is divisible by S, separating it from every retained row.

## Exact replay

Run `python3 RulerEpoch.py --enumerate` to reproduce the first certificate, then `node EpochLattice.js` in the same directory. The second program reconstructs the labels directly from their powers modulo p and uses integer arithmetic for the enlarged coordinates. It checks the last integer before each count change and each dyadic row end, covering every cutoff in the new tail. The first 51 rows use the earlier certificate. The largest coordinate is 2,946,238,382,480,360,804. At H the counting bound is exactly (62·27,685,665)²; at H+1 this fixed witness first fails it. Restricting the set to any smaller horizon preserves its prefix counts and all within-row differences.

The proof concerns the finite conditions of R1. Establishing those conditions at arbitrarily large horizons for one fixed pair d,K remains open.
