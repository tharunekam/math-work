# Shared-affine row capacity: nonbinary extension and scoped independent review

Research only. No root proof, official acceptance or publication. Run lts-w32-20261212t011735z-affine-review. The exact root is actively held by generation 142, lts-w32-20261212t005010z, until 02:36 UTC on 2026-12-12. This separate checkpoint neither takes that lease nor modifies the aggregate checker. It reviews pinned evidence and extends the shared-affine construction to nonbinary local alphabets. It is not a claim of historical novelty or external mathematical review.

## Exact numerical versus symbolic collision budget

Let g>=2, let distinct integer offsets a_i give distinct odd primes p_i=q+t a_i, t nonzero, Q=product p_i, w_i=Q/p_i. Let V be the actual set of mixed local displacement words v=(v_1,...,v_g), v_i in Z^2, with arbitrary masks allowed. The numerical squared distance is D(v)=|sum_i w_i v_i|^2. For each i let L_i=lcm_{j!=i}|a_j-a_i|, m_i(v)=|v_i|^2, and S_i(v)=sum_{j!=i} [L_i/(a_j-a_i)] <v_i,v_j>. Let U_i bound the range diameter of m_i and T_i bound the range diameter of S_i (both over V). Suppose U_i<p_i. A valid explicit T_i is the sum over j!=i of |L_i/(a_j-a_i)| times the range diameter of the attainable local dot products. The statement does not require independent local words.

The full vector (m_i,S_i)_i is a COMPLETE symbolic norm invariant, not just a necessary congruence fingerprint. Indeed
|sum v_i/(z+a_i)|^2 = sum m_i/(z+a_i)^2 + 2 sum (S_i/L_i)/(z+a_i)
as a rational function over Q (formal real dot product). Uniqueness of partial fractions gives the converse: multiply by (z+a_i)^2 and evaluate at -a_i, then remove the double poles and multiply by (z+a_i). Also sum_i S_i/L_i=0, by cancellation of ordered pairs. Equal symbolic labels always give equal numerical labels.

If D(v)=D(u), reduction mod p_i gives w_i^2(m_i(v)-m_i(u))=0 mod p_i. Since w_i invertible and U_i<p_i, all m_i agree as integers. Subtract diagonal terms and divide the equality by the nonzero integer 2Q. This leaves sum_{i<j} (dot_v-dot_u) Q/(p_i p_j)=0. Reducing mod p_i leaves only incident terms, and dividing by the invertible residue Q/p_i gives sum_{j!=i} (dot_v-dot_u)/p_j=0 in F_{p_i}. As p_j=t(a_j-a_i) mod p_i, t and every a_j-a_i are invertible mod p_i (otherwise p_i would divide a different prime). Hence S_i(v)=S_i(u) mod p_i. This derivation uses actual equal distances, not a surrogate norm.

For a fixed numerical label the possible m_i are therefore unique and each S_i lies in a fixed residue class in an interval of diameter T_i, with at most c_i=1+floor(T_i/p_i) possibilities. The zero-sum relation determines any one omitted S_i from the rest. Thus, writing C for the actual number of attained full symbolic labels and K for the actual numerical palette,
    C / min_j product_{i!=j} c_i <= K <= C.
In particular, if all but at most one p_i exceed T_i, then K=C, with no accidental numerical mergers. The omitted row can have a large collision capacity. This proves an exact finite range/collision-budget obstruction for nonbinary digit alphabets as well as unit directions. It does not prove that C is small or large at root scale for arbitrary masks. The affine primes share one pair of parameters; this is not a construction of independently separated blocks with growing weighted prime mass.

## Actual coordinate experiments

Use A_i=(a,a), B_i=(b,2s_i-3-b), 0<=a,b<s_i, with local sizes s_i=2 or 3 and the weights w_i. The odd intercept gives disjoint local diagonals; injectivity of each coordinate word is checked by pairwise-coprime residues, since digit differences have absolute value <p_i. The code checks full color cardinality and disjointness. It enumerates every actual squared distance both from explicit endpoints and by local displacement words, and compares the full frequency maps. All signatures are attained. On the first three cases it also computes polynomial norm coefficients independently and checks both directions of the signature equivalence.

Five nonbinary cases, total 584,982 complete mixed edges per arithmetic loop:
n=18: K=C=103, budget=4, maximum actual fiber=12, primitive.
n=243 (offsets 0,1,2,3,4): K=C=25,839, budget=4, maximum fiber=16, primitive.
n=243 (offsets 0,2,3,4,6): K=C=25,749, budget=1, maximum fiber=16, primitive.
n=216: K=C=17,019, budget=1, maximum fiber=12, nonprimitive.
n=648: K=C=170,800, budget=1, maximum fiber=12, primitive.
Even the two cases with budget>1 have no numerical mergers. Three cases meet the complete numerical/symbolic equivalence theorem, including the n=216 case where one row is over budget but can be omitted. These are negative construction results at root scale; neither selected-edge counts nor support counts are reported as full K.

## Review and limitations

The ordinary proof was checked against both modular expansions and exact enumeration. This is a separate same-assistant review of the foreground's pinned affine work, not an external review. Choice of affine prime seeds, alphabet sizes and controls is by this reviewer. No independent rank or weighted-mass claim is made. A standalone Lean interface is a candidate, not kernel verified; the foreground owns the shared aggregate and no local Lean is available. The balanced root is open. Continue only with exact-target lease checks.
