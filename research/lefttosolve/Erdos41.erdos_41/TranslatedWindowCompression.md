# Compressing translated cubic windows into one near-critical B₃ row

Suppose that an increasing integer B₃ sequence A has constants C,η>0 such that for every sufficiently large n, a translated interval of length Cn³ contains at least ηn of its first n sites. Then there is an increasing integer B₃ sequence B satisfying, simultaneously for all sufficiently large r,

b_r ≤ r³ (log r)³ exp(O(√(log log r))).

In particular one and the same sequence has b_r=O_ε(r³(log r)^(3+ε)) for every ε>0. The hypothesis is equivalent, with changes of constants, to positive normalized sixth-moment mass in the physical band ||θ||≤1/n³ along every large prefix; see [MaximalFourierPhaseDimension.md](MaximalFourierPhaseDimension.md). The conclusion gives finite multiplicative logarithmic losses. It does not establish an O(r³) bound.

## Disjoint donors with translated coordinates

Take an integer B₀>2/η and n_j=B₀^j. After discarding finitely many indices, intersect the translated interval supplied at n_j with sites of ranks n_{j−1}+1,…,n_j. At least ηn_j/2 sites remain. Subtract a common integer t_j from them, obtaining X_j⊂[0,Cn_j³+1]. Any two triples chosen from these sets with equal native sums AND equal multisets of stage indices are identical as triples of labelled sites: the t_j cancel with multiplicity, then apply the original B₃ property on the disjoint rank blocks. The X_j do not have to form a B₃ union after their separate translations.

## An integer code recovering two coordinates from any triple sum

For nonnegative integers x,t use their binary digits, least significant first. Set d_l=2^(l²), l≥0, and d_(−1)=0. Fix an increasing integral schedule m_l of cumulative tag bits, m_(−1)=0. At each level l concatenate the following segments in increasing order of significance:

1. The data bits of x in [d_(l−1),d_l), followed by two zero guard bits.
2. The tag bits of t in [m_(l−1),m_l), followed by two zero guard bits.

Read the resulting finite-support bit string as one nonnegative integer H(x,t). In a sum of three such integers, each payload of width w contributes at most 3(2^w−1)<2^(w+2). Each sum of the payload integers is consequently determined by the corresponding w+2-bit segment. Multiplying these decoded sums by their original powers of two and adding recovers Σx and Σt separately. The encoding is also injective.

Take an increasing B₃ tag sequence s_j. Then the set of integers H(x,s_j) over x∈X_j is B₃. Indeed the decoded tag sums determine the multisets of j by the B₃ property of the tags. The decoded x sums then imply equality of the original site triples by the translation argument. This uses the labels of the actual windows even when they meet at different physical positions.

## Uniform size bound and a second use of the construction

Let d=C₀j+O(1), rounded to an integer, be the common bit-length bound for x≤C B₀^(3j)+1, chosen so that 2^d=O(B₀^(3j)). Let l be the integer with d_l≤d<d_(l+1). If s_j fits in the first m_l tag bits, every tag bit lies at or below the location following the first d_l data bits. Data bits beyond d_l and up to d lie in the next level before any further tag bits. The bit-length of H(x,s_j) is at most d+m_l+4(l+1)+O(1).

First take a greedy B₃ tag sequence with s_j=O(j⁵). In the smallest-admissible construction, all integers smaller than the next chosen site are occupied or already forbidden relative to the preceding sites, since past obstructions persist. Each forbidden site solves h x = sum U−sum V with 1≤h≤3, where the old multisets together have at most five entries, after canceling both occurrences of x. Thus there are O(j⁵) possibilities. Use m_l=ceil(5(l+1)²)+C₁ with any sufficiently large constant C₁. It covers the required tags and m_l≤5log₂(j+2)+O(√log(j+2)). The height of all encoded points at stage j is O(n_j³ j⁵ exp(O(√log j))). Each stage has at least c n_j points and adjacent n_j have a fixed ratio. For every rank r take the first j with c n_j≥r; sorting the full integer union therefore gives an increasing B₃ row of height O(r³(log r)^6).

Use this row as the tag sequence in a fresh application to the same original donors. Its tags satisfy s_j=O(j³(log(j+2))^6). Now take m_l=ceil(3(l+1)²+20log₂(l+2))+C₂. Since log₂ j<(l+1)²+O(1) and log₂ log(j+2)≤2log₂(l+2)+O(1), this schedule suffices. Conversely m_l=3log₂(j+2)+O(√log(j+2)), and the number of guard bits is O(√log(j+2)). Sorting the encoded points as above gives the asserted single-row bound.

The reciprocal bound describes actual occurrence ranks, independently of where the original windows were centered. If the original sequence already meets the cubic cap then it itself supplies such windows. No existence of translated cubic windows on every rank is asserted for general B₃ sequences.

## Arbitrary fixed order

The same proof holds for every fixed h≥2, using an ambient B_h row, windows of length Cn^h, B_h tags and ceil(log₂ h) guard bits per segment. The initial greedy tag price is O(j^(2h−1)); the encoded row gives O(r^h (log r)^(2h)) and can be reused as the tag sequence. In the second application allocate h(l+1)²+O_h(log(l+2)) cumulative tag bits at level l. This gives r^h (log r)^h exp(O_h(√log log r)). The window/energy comparison also extends directly to the 2h-th near-origin moment with n^h in place of n³, by coefficient positivity for the lower estimate and |F|^(2h)≤n^(2h−2)|F|² for the upper estimate.

[Triple carry lemma](finite-packing/GuardedWindowDigits.lean) · [Native codec test](verify_translated_window_codec.js) · [Finite replay](receipts/translated-window-codec.json). The carry lemma addresses arithmetic decoding; it does not formalize the asymptotic compression theorem.

## A lower bound for unrestricted two-coordinate encoders

Suppose an integer code on all pairs (x,j), 0≤x≤X and 1≤j≤J, allows the decoder to recover the native sum and the multiset of h stage labels from every h-fold code sum. If every codeword is in [0,U], then

hU+1 ≥ (X+1) binom(J+h−1,h).

For every native target s between zero and X and every multiset of h labels, attach s to the first chosen label and zero to the others. Two different outputs to be decoded must correspond to different integer sums. Taking J comparable to log n and X comparable to n^h forces overhead of order (log n)^h for this unrestricted interface. A constant-overhead improvement would need to use the actual sparse donor supports or weaker data to decode. The guarded carry kernel passed the pinned three-source compilation recorded in [the checker receipt](receipts/translated-window-carry-kernel.json).
