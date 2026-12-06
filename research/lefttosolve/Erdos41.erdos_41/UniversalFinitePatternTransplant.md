# Transplanting every finite Bₕ pattern into one near-source sequence

Let h≥2 and let a₁<a₂<⋯ be any infinite Bₕ sequence of nonnegative integers, with repetitions allowed in the h-sum definition. For every nondecreasing function G(n)→∞ there is an infinite Bₕ sequence b₁<b₂<⋯ with

    b_n ≤ G(n) a_n  for all sufficiently large n.

It contains positive integer homothetic copies of every finite integer Bₕ pattern as consecutive runs of its ordered terms, arbitrarily far out. Around each prescribed copy one may insist on an arbitrarily large empty interval on both sides in units of its dilation. A distinguished strictly increasing image of the original sequence has relative density one among the new terms.

Consequently the pointed local limits of suitable affine rescalings of this one set include every finite or infinite integer Bₕ subset of the nonnegative integers containing 0. For an infinite target one selects successively longer finite initial subsets. There are only countably many finite patterns to schedule, even though the limiting family is uncountable. In particular, if a cubically bounded B₃ sequence exists, there is such a universal sequence with b_n≤D G(n)n³ for every prescribed divergent loss G. A polynomial exponent available unconditionally for any infinite Bₕ construction is preserved by choosing G(n)=n^o(1).

## Mixed radices and separate finite fibres

List any desired sequence of finite Bₕ patterns S_j, j≥0, translated to least term 0. Repetitions are allowed in the list; for universality list every finite Bₕ pattern infinitely often. Put m_j=max S_j and choose integer q_j=h(m_j+1). Choose the input block radices c_j≥2 successively as large as needed below. Input place values are C₀=1, C_(j+1)=c_j C_j. Output place values are L₀=1,

    M_j=h c_j L_j,       L_(j+1)=q_j M_j.

Each output stage consists of a main digit of radix h c_j at weight L_j and an auxiliary digit of radix q_j at weight M_j. For x=Σ d_j C_j in the input radices (0≤d_j<c_j), put Φ(x)=Σ d_j L_j. This is increasing with Φ(x+1)−Φ(x)≥1 by comparing the highest differing digit. Set K_j=L_j/C_j=∏_(i<j) h q_i. For C_j≤x<C_(j+1) one has Φ(x)≤K_j x. The ratios K_j depend only on the prescribed patterns, not on the freely chosen input radices.

In choosing c_j, require C_(j+1)>a_N for some N such that G(n)≥K_(j+1) for all n>N. This ensures Φ(a_n)≤G(n)a_n eventually, including at all later block boundaries. Start with all Φ(a_i). For distinct source indices i_j chosen below, replace the single point Φ(a_(i_j)) by its full fibre

    { Φ(a_(i_j)) + M_j s : s∈S_j }.

The original point stays, since 0∈S_j.

In a sum of h encoded elements, each main digit sum is at most h(c_j−1)<h c_j, and each auxiliary sum is at most h m_j<q_j. Thus no output digit carries. An equality of h-sums recovers equality of every main digit sum. Weighting those digits with the original C_j gives equality of the h original source values, hence equality of their multisets by Bₕ. For each selected source the number of its occurrences agrees on both sides. Its private auxiliary digit then equates sums of the same number of members of S_j. Pad to h terms by zeros to recover equality of their multisets. Unselected sources have a single target value. This proves Bₕ for the full union.

## Consecutive runs, empty collars and rank control

Every infinite Bₕ sequence is a Sidon sequence: pad a two-sum equality to h with a fixed member. Its positive consecutive gaps are all different by two-sum uniqueness, and therefore tend to infinity. Choose i_j successively, increasing by at least two, so both adjacent gaps of a at i_j exceed M_j(m_j+R_j+1), where R_j is any desired collar size, measured in units M_j. The gaps of Φ(a) are no smaller. The inserted fibre stays in the gap before the next main point, and its left and right intervals of length R_j M_j contain no other points. Earlier and later fibres do not enter these intervals. For the earlier side use the separation of the selected source indices: each earlier fibre ends before the main point following its own source, at most the main point immediately preceding i_j.

Require also i_j≥2^j(1+Σ_(k≤j)|S_k|). The number of inserted non-main points up to the j-th fibre is then o(i_j), and between consecutive fibres it does not increase. The Φ-image of the source thus has relative density one. Since b contains every Φ(a_n), one has b_n≤Φ(a_n), which proves the rank bound.

Taking R_j→∞ gives the asserted pointed local limits. For any fixed bounded observation window, a sufficiently long target prefix captures all target sites in that window, and the prescribed empty collars exclude foreign points there. This realization concerns ordinary integer Bₕ without restrictions on a line chart, field, periodic model, or prescribed residue representation.
