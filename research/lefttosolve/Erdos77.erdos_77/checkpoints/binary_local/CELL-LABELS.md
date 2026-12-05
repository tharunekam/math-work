# Arbitrary labels on individual grid cells

Let G,H be two (k,k)-avoiders of order N. A cell (x,y) can carry any of q labels, even after inspecting both entire graphs. Edges in one row or column retain the original color. Edges with different coordinates use an arbitrary table of the two endpoint cell labels and the two original factor-edge colors. The same rule must be used for cells with the same label pair and seed colors. Per-cell labels can encode any endpoint-label scheme, while the converse need not hold.

A monochromatic set of size at least ts must occur under the integral conditions below. Here t,s are positive, A is an upper bound on R(t,k), B on R(s,k), and A≥t. Choose a most frequent cell label and let S comprise its cells. Then |S|≥N²/q. Call a row or column heavy if it contains at least L=floor(N/(2q)) cells of S. At least L rows and L columns are heavy. Indeed, if h columns are heavy, |S|≤hN+(N−h)L≤hN+N²/(2q), giving h≥N/(2q); the row calculation is identical.

Restrict to this cell label. The table reduces to a Boolean function f of the two factor colors. If f(c,c)=c, count c-colored row t-cliques inside the heavy columns. In any heavy fiber of size d≥L≥A there are at least choose(d,t)/choose(A,t) such cliques: each A-subset contains some c-clique by the opposite-k avoidance, and any fixed t-clique belongs to choose(d−t,A−t) such subsets. A second incidence count therefore gives one row clique shared by at least B heavy columns whenever

    (B−1) choose(N,t) choose(A,t) < L choose(L,t).

The common columns contain a c-colored s-clique by their opposite-k avoidance. The resulting rectangle of t*s cells is monochromatic. When f has a constant c-row of value d, choose a c-clique on t heavy rows and greedily choose disjoint d-colored s-cliques inside each selected row's S-neighborhood. This works if L≥B+(t−1)s and L≥A. The transposed argument handles a constant column. A Boolean table with no color-preserving diagonal entry necessarily has a constant row or a constant column (previous RamseyGridRules.classify).

One sufficient condition for all inequalities is

    N ≥ (4q)^(t+1) * choose(A,t) * [B+(t−1)s+A+2t].

Indeed L≥N/(4q) once N≥4q, and L−t+1≥N/(4q) once N≥4qt. The ratio choose(L,t)/choose(N,t) is at least ((L−t+1)/N)^t. These imply L choose(L,t) ≥ choose(N,t) choose(A,t) B. The hypotheses ensure B>0, choose(N,t)>0, and choose(A,t)>0, giving the required strict inequality with B−1.

Take t=42 and s=ceil(k/21), so ts≥2k. Erdős–Szekeres gives A=choose(k+40,41), growing polynomially. It also gives B≤choose(k+s,s)≤choose(22s,s). The binomial expansion at 1/21 proves choose(22s,s)≤(22^22/21^21)^s<60^s; the comparison 22^22<60*21^21 is an integer check. The classical first-moment lower bound gives N≥k*2^floor((k−6)/2) eventually at critical order. Taking logarithms, every growth rate for q strictly below [log(2)/2−log(60)/21]/43 is excluded; this threshold is approximately 0.0035257 (natural logs). In particular every q≤exp(0.0035 k) eventually fails. Equivalently, an indefinitely successful critical construction of this particular table form requires exponentially many cell labels. Independent per-edge randomness and unbounded edge tables remain outside this finite model.

At k=131072, this sufficient numerical condition already excludes all q≤2^148. At k=1000000 it excludes all q≤2^4451. The accompanying script uses exact integers and the coarse 60^s bound. The first two Lean counting lemmas and the many-columns lemma are being checked independently. This is research support for Erdős 77; it establishes neither existence nor value of the canonical limit.

The explicit pure-integer specialization in RamseyCellExponent.lean uses t=42, s=ceil(k/21), q≤2^floor(k/200) and k≥2^40. Dyadic induction gives (k+100)^1765≤2^floor(k/4200). The separate check 2^903*60^200≤2^2086 leaves enough room for the finite fiber losses. RamseyCellCritical.lean combines this with Erdős's original first-moment finite coloring theorem, via the pinned published Lean source and the established FormalConjectures diagonal graph adapter. The full strict compiler run is pending.

The strengthened shape lemmas also return the common label on every selected cell. In RamseyCellAtomCritical.lean the ambient graph can have arbitrary colors independently on all edges outside a single distinguished label class, including edges between all other grid cells. If the coloring avoids a 2k-clique and the distinguished class internally uses one two-factor table, its size m satisfies 2^floor(k/200) m < N² at critical order, for k≥2^40. This applies to highly nonuniform label distributions and to classes selected without a finite alphabet. No hypothesis on a differently labeled edge is needed.
