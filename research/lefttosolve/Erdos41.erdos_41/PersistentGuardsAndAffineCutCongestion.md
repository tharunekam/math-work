# Persistent four-site guards and simultaneous crossings of an arbitrary affine fold

Fix a deletion envelope ε(n)→0 and any finite ordinary B₃ seed. There exists a one-sided ordinary B₃ source A, written as successive disjoint finite blocks E_i after the seed, with positive upper cubic density and with the following property. From each E_i delete at most ε(|E_i|)|E_i| sites, obtaining retained blocks T_i. Independently apply one affine map

    x ↦ σ_i d_i x + t_i,   σ_i∈{−1,1},  d_i∈ℕ_{>0},  t_i∈ℤ,

to the entire retained block. Assume each full image lies in the nonnegative integers and their union Y is ordinary B₃. A fixed finite set of additional target sites, including an image of the seed, is allowed provided Y is B₃. The images may overlap, interleave, or occur in any order.

If Y(H)≥c H^(1/3) eventually for some c>0, then d_i→∞. Along *every* source density dip H→∞ with A(H)=o(H^(1/3)), for each sufficiently large fixed M at least c₁ M^(1/3) distinct image blocks of slope magnitude >M must have their smallest site ≤H and their largest site >H. In each counted block a site from the source side x>H has mapped to ≤H. Here c₁ depends only on c. In fact the lacunary source below has a stronger all-horizon property. At every large H, all but o(H^(1/3)) of the distinct target sites through H are supplied as sole sites of distinct later blocks meeting [0,H]. Each such block has minimum at that site and has maximum >H. Thus a positive-density target forces at least (c−o(1))H^(1/3) simultaneous, arbitrarily high-slope hull crossings at **every** large cut.

A single block can in addition force near-injective reduction of the whole target modulo its slope on long intervals. With a prescribed test range G_i much larger than |F_(i−1)|⁴, positive density implies liminf d_i/sqrt(G_i)≥c^(3/2). The ranges may be chosen at construction time to force the slopes to outgrow any specified envelope.

The same source has much stronger prescribed bands of cuts. Given δ_j↓0 one can pick increasing H_j from any supplied unbounded set of positive radii, and choose arbitrarily large finite U_j≥H_j after each H_j. On all H∈[H_j,U_j],

    sup_y |A∩[y−H,y+H]| ≤ δ_j H^(1/3).

If Y has the above positive lower density, then at every such sufficiently late cut, at least (c−o(1))H^(1/3) different image blocks physically straddle H. Each sends exactly one site into [0,H], from a source site >H. Uniformly on the band, every one of these blocks has dilation at least min_(i>j)d_i→∞. These conclusions also hold when the block deletions depend on the entire construction and the chosen maps.

## Installing all missing short differences in each late block

Use the dense extension theorem in DenseWholePairSumPatterns.md. For a finite B₃ source F and any finite pattern S with Δ⁺S disjoint from Δ⁺F, it appends, at an arbitrarily large prime p, a block E in [60000p³,70000p³] with (p−1)/2≤|E|≤p. At least η_(F,S)p copies of S occur in strict pair sums, vertex-disjoint across all positions and copies. The explicit construction gives a distinct field parameter t at every site, high digit B² cent_p(t), middle digit B cent_p(t³), and a low digit between 0 and 6p, with B=64p and common offset. Thus any two sites of E differ in absolute value by at least B²−B(p−1)−6p>4000p². These are inputs from the earlier dense extension, including its constant-price unmarked core.

At stage i, let F be all old sites. Choose any integer G_i≥i, as large as desired in terms of the old data and the prescribed envelope, before choosing the new prime. Take every integer v≤G_i, v≥1, absent from Δ⁺F. Form S by placing one pair {h,h+v} per such v far enough above every previously placed pair that all cross-pair differences exceed diam F (use 0 when F has fewer than two sites). If there are no missing v use a singleton. Then Δ⁺S is disjoint from Δ⁺F. Take p sufficiently large for the extension, with p≥i(1+|F|), and so ε(n)<η_(F,S)/2 for every n≥(p−1)/2. Any allowed deletion destroys at most one vertex-disjoint pattern copy per deleted site, leaving an intact entire copy. Consequently, for every fixed v outside Δ⁺A, every sufficiently late T_i has four distinct sites with pair-sum difference v. Indeed v is absent from every old source F and is tested at every i≥v. No completeness claim about source gaps lost upon deletion is needed.

To obtain the prescribed sparse bands, after stage j with old set F_j select H_j beyond its endpoint so large that |F_j|+1≤δ_j H_j^(1/3); also exceed all previous bands. Choose the desired finite U_j. In choosing the next prime and every later prime impose separation by more than 2U_j both within the new block and between it and all earlier sites. This follows from the displayed gap bound and the new block's distant physical location. Thus an interval of length 2U_j contains at most one source site from stages i>j. Every interval of radius H≤U_j contains at most |F_j|+1 sites. All the positive upper density conclusions follow along the block endpoints from their size and height; they still hold after the allowed deletions.

## A recurring slope confines the whole target to finitely many source copies

In any B₃ set a positive native gap cannot equal a pair-sum difference on four distinct sites. Otherwise transposing one site gives a three-sum equality in which the two distinct positive sites from one summand pair cannot both cancel against the one extra site on the opposite side. This remains true if the native gap shares sites with the witness.

Suppose d occurs as slope magnitude on infinitely many indices. If a native target gap equals dv and v is absent from Δ⁺A, use a sufficiently late recurring-d block to see an intact four-site witness for v. Its affine image gives a target four-site witness for dv (swap pairs after reflection), a contradiction. Thus all nonzero target gaps divisible by d, on division by d and passage to absolute values, are native source gaps.

For each nonempty residue r mod d let Q_r={(y−r)/d:y∈Y, y≡r mod d}. Its positive gaps lie in Δ⁺A. We include the elementary dictionary argument for this exact situation. Anchor at the minimum q₀ of Q_r. Each other q has a unique ordered pair a_q>b_q of A with q−q₀=a_q−b_q, since B₃ implies Sidonicity by padding. For q≠q', the difference of these two labelled gaps is again a signed native gap. If the two ordered source pairs share neither head nor tail, their four-term difference has disjoint positive and negative supports: a_q cannot equal b_q, b_q' cannot equal a_q', and the other equalities are precisely shared heads or shared tails. Even if a same-side site is repeated, equality to a signed native gap would give a three-sum equality in which both positive occurrences have to be supplied by just one extra opposite occurrence. This is impossible. Thus any two anchor labels share a head or a tail. The entire family shares one head or one tail: if two tails differ then those labels share a head and any third label with different head would need to have both tails. With the anchor included this puts Q_r inside a translate of A or of −A. Empty and singleton classes cause no problem.

There are at most d such fixed copies. For a dip band, Y(H) is bounded by d times the supremum of the source count in an interval of length H (each class in fact needs only length H/d). The prescribed bands therefore contradict positive lower cubic density. It follows that any fold with positive lower density has only finitely many indices at each fixed slope magnitude, equivalently d_i→∞. This deduction allows arbitrarily many translations even when the slope is fixed.

## A single guarded block tests the target modulo its dilation

The availability of the arbitrary finite guard range G_i yields an obstruction before any slope recurs. For one retained block, write d=d_i, F=F_(i−1), n=|F| and G=G_i. Every target native gap of the form dv, 1≤v≤G, comes from a v in Δ⁺F. Otherwise this same block supplies its intact four-site guard, a contradiction. Let I be *any* interval of length at most dG and let m_r be the number of target sites inside it in residue r modulo d. All positive pair gaps within any residue, divided by d, belong to Δ⁺F. The target is Sidon, so these differences are distinct even between two different residue classes. Therefore

    Σ_r binom(m_r,2) ≤ binom(n,2),
    |Y∩I| ≤ d + min(binom(n,2), sqrt(d n(n−1))).

Indeed the number of sites beyond one per occupied class is Σ_r(m_r−1)₊, bounded both by the pair count and by sqrt(d Σ_r m_r(m_r−1)). Deleting at most binom(n,2) sites in I gives an injective reduction modulo d. The anchored dictionary argument also shows that each divided residue class inside I lies in one signed translate of F when n≥1. For n=0 every such class has at most one site.

Choose G_i so large that G_i/(1+n)^4→∞. If Y(H)≥c H^(1/3) eventually, apply the bound on [0,dG]. With X=d/sqrt(G) it implies

    c ≤ X^(2/3) + (n/G^(1/4)) X^(1/6).

Along any subsequence on which X stays bounded the second term tends to zero; an unbounded liminf already suffices. Hence

    liminf_(i→∞) d_i/sqrt(G_i) ≥ c^(3/2).

Consequently the constructive source can force d_i/D_i→∞ for *any prescribed positive finite sequence* D_i, by requiring also G_i≥i²(1+D_i)² at stage i. These lower bounds concern each individual stage, even when its affine map, translations and deletion choices depend on the full source. The constants in the dense planting can deteriorate with the finite guard pattern; its prime is chosen only after the pattern, so this does not affect the assertion.

## Localized counting and genuine image-hull crossings

For arbitrary H, discard the fixed finite target extras and target sites arising from source sites ≤H, costing at most O(1)+A(H). For a fixed M the finitely many blocks with d_i≤M contribute O_M(1) further sites. Among the remaining blocks meeting [0,H] via a source site x>H, the preimage of [0,H] has diameter at most H/d_i. If a source interval of diameter h contains m sites, binom(m+2,3)≤3h+1 by counting three-sums in the interval of possible totals. Each contributing block therefore supplies at most (18H/d_i+6)^(1/3) sites. This also proves the sharper weighted inequality

    Y(H) ≤ A(H)+O_M(1) + Σ_(crossing candidates i, d_i>M) (18H/d_i+6)^(1/3).

The contributing index set may be infinite if overlapping images are allowed; in that case the crossing-count assertion already holds whenever the following span condition applies. For the dense retained blocks and sufficiently large i, |T_i|≥p_i/3. The same three-sum count gives diam T_i≥p_i³/1000, whereas max E_i≤70000p_i³. Thus whenever max E_i>H and d_i>70,000,000, the target block has diameter >H. An image containing a point in [0,H] then has a largest point >H, since all its sites are nonnegative. In particular every contributing high-slope block genuinely straddles the cut for large H; the finitely many initial blocks are absorbed in O_M(1).

Now take A(H)=o(H^(1/3)) along any dip. For H≥M every high-slope block contributes at most (24H/M)^(1/3). A positive target lower count forces at least (c/(2·24^(1/3)))M^(1/3) distinct crossing high-slope blocks for all sufficiently late H on this dip.

On the prescribed band [H_j,U_j] one can use the actual tail spacing. All tail source sites exceed H and any two from a given tail block differ by more than 2U_j. Thus its affine image can put at most one site below H. All but |F_j|+O(1) target sites through H must come from distinct blocks with i>j. For j sufficiently large every such block retains at least two sites. Its diameter exceeds H, so each contributing image has a point strictly above H as well. The number of these genuine image-hull crossings is at least cH^(1/3)−|F_j|−O(1) uniformly throughout the band. Their slopes also tend uniformly to infinity by the recurrence exclusion.

## All-horizon critical-order congestion and reduction to block minima

Set L_i=max E_i and group an arbitrary large H by L_(i−1)≤H<L_i. The index i tends to infinity with H. By the prime growth choice, all old sites through stage i−2 number o(p_(i−1))=o(H^(1/3)), since L_(i−1)≥60000p_(i−1)³. The source interval estimate bounds the target contributions of blocks i−1 and i by

    (18H/d_(i−1)+6)^(1/3) + (18H/d_i+6)^(1/3).

When d_i→∞ this is o(H^(1/3)), uniformly in the whole indicated H range. Every block after i has all source sites above H and has internal spacing >2H, because U_i≥H_i>L_i and future spacing exceeds 2U_i. Each such block sends at most one site to [0,H]. If it sends one, that site is its minimum and the entire remaining image lies above H. Hence at least

    Y(H) − |F_(i−2)| − (18H/d_(i−1)+6)^(1/3) − (18H/d_i+6)^(1/3) − O(1)

distinct target sites are supplied by genuinely straddling blocks after i, each counted using a different block. Their dilation magnitudes are uniformly at least the tail infimum min_(k>i)d_k. This proves the stronger all-horizon assertion and includes cuts at which the original source itself is dense.

In particular, for every selection of affine maps with d_i→∞, let W be the set of distinct minima of the nonempty retained block images. Then

    0 ≤ Y(H)−W(H) = o(H^(1/3)).

This estimate requires no additive assumption on the image once d_i→∞ is known. If Y is B₃, W is a genuine B₃ subset. Thus a successful fold would already have to produce a complete counterexample to the original lower-density conjecture using only one minimum per block. The retained sites internal to the blocks contribute a lower-order count at every horizon.

This proof reconstructs the scheduled run's reported arbitrary-order crossing assertion from the published dense extension and gives the stronger simultaneous-band count. The scheduled run's private original proof and checker were unavailable for a statement-by-statement comparison. The result treats one affine map per entire retained block and leaves unrestricted Erdős #41 open.

The independent checker exhausts normalized gap-dictionary cliques of small ordinary parents, audits the modular-count condition on 19,614 windows with 32,793 occupied residue classes, tests actual mixed guard blocks after adaptive deletions, and constructs a genuine finite example with interleaved and reflected image hulls. The latter attains one target site per straddling block on the chosen cuts.
