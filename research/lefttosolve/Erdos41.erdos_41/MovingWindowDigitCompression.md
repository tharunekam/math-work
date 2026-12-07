# Compressing dense moving windows of a genuine integer B₃ sequence

For an ordinary B₃ set A⊂ℕ let M_A(H) be the largest number of its elements in an interval of integer diameter H. Suppose one and the same A satisfies M_A(H)≥c H^(1/3) at every sufficiently large H. The locations of its successful windows can be arbitrarily far from the origin. Then there exists an ordinary infinite B₃ sequence b₁<b₂<⋯ with

    b_n ≤ C n³ (log n)³ exp(C sqrt(log log n))                  (n large).

In particular a single output row has counting function at least X^(1/3)/[(log X) exp(C sqrt(log log X))] at all large X. No assumption about the counting function of A at the origin is needed. The output may differ from A. The initial assumption has not been proved for an unconditional example. The claimed conclusion still allows the normalized liminf in Erdős 41 to be zero.

## Disjoint source blocks

Fix an integer R≥2, sufficiently large that 1/(R^(1/3)−1)≤1/4. Put H_j=R^j. At each large j choose a window of diameter H_j having at least c H_j^(1/3) sites, and retain exactly floor(cH_j^(1/3)/2) sites distinct from all sites retained at earlier stages. This is possible by the geometric sum bound on the earlier selections. Call them F_j, and subtract the leftmost site o_j from every member to obtain D_j⊂[0,H_j]. If three local values and another three have equal sums and equal multisets of block indices, adding back the corresponding origins gives an equality of original triple sums. B₃ of A recovers the original multiset. Disjointness then recovers the multiset of pairs (local value,block index).

The rest of the proof works under this last uniqueness property alone. Thus a family of finite local blocks from different models needs a proof of compatibility across colours before it can be used here. A separate finite B₃ row for each size does not supply the premise.

## Integer coding with independently retrievable sums

Choose distinct nonnegative scalar tags t_j forming an ordinary B₃ set. Encode a local integer x with its tag t_j into a single nonnegative E(x,t_j). The implementation is in base two. Fix an integer beta≥1. For k≥0 put

    L_k = 2^(k²),       S_k = beta k²+8k,        L_{−1}=0.

In increasing order k, write the raw binary digits of x in positions [L_{k−1},L_k), two zero guard bits, the raw binary digits of t in positions [S_k,S_{k+1}), and two more zero guard bits. The indicated intervals are positions in the two original numbers, before interleaving. The first position has index zero. All numbers have only finitely many nonzero digits.

In a sum of three codewords, each input field of width w contributes at most 3(2^w−1)<2^(w+2). It occupies only its field and its own two guard bits. All field sums can therefore be read exactly, even with repeated summands. Putting data-field sums back at their original data positions yields the ordinary sum of the three x values. Doing so separately for the tag fields yields the sum of the three tags. Equality of encoded sums implies equality of both these decoded sums. Tag B₃ and injectivity of the enumeration recover the three block indices up to permutation. The compatibility of the original blocks now proves B₃ of the encoded row. The coding is injective on individual (x,tag) pairs as well.

## Bit budget

Suppose t_j≤Cj^beta (log(2+j))^K with fixed K. Write l=ceil(log₂(1+H_j)), which is comparable to j and at least j. A tag field at a raw data boundary L_k>l is all zero at every sufficiently large j. Indeed k²>log₂ l, while

    S_k = beta k²+8k > beta log₂ j + K log₂ log(2+j) + log₂ C

for such j. Thus every nonzero bit of a member of block j occurs by raw data position l, after allowing all inserted fields with L_k≤l. There are at most 1+sqrt(log₂ l) such fields. If k is the last such index, their total tag width is S_(k+1)≤beta log₂ l+O(sqrt(log l)+1), by telescoping. Each field adds four guard positions. Hence every encoded member of block j satisfies

    E(x,t_j) ≤ C H_j j^beta exp(C sqrt(log j)).

Zeros near the leading end of x cause no problem because the same bound uses the upper horizon of the entire block. The constants can change with beta, K and R.

As the size of block j is comparable to H_j^(1/3), take the smallest j with floor(cH_j^(1/3)/2)≥n. Its n distinct encoded elements alone suffice to bound the nth smallest member b_n of the full row. Since H_j=O(n³) and j=O(log n), the price bound is

    b_n ≤ C n³ (log n)^beta exp(C sqrt(log log n)).

## Obtaining the tag exponent three without assuming the open conjecture

For a first pass use greedy tags. With j−1 old tags, a forbidden new number t causes a triple collision whose unequal multiplicities of t leave l t equal to a signed expression in at most five old entries, 1≤|l|≤3. Equal multiplicities would already give a collision in the old row, using the padded B₂ and B₁ consequences as needed. There are O((j+1)^5) such values. Forbid old entries too and select the least admissible number. Then the distinct tags are ≤C(j+1)^5. With beta=5, the first pass therefore produces an actual B₃ sequence c_j≤Cj³(log j)^5 exp(C sqrt(log log j)).

Use these c_j as the tags in a second encoding of the original local blocks. They satisfy c_j≤C'j³(log(2+j))^6 after changing the constant. The bit budget with beta=3 and K=6 proves the asserted bound for one fixed infinite output. Both passes have finite codewords at each entry. Conditioning or taking a new row for each final n is unnecessary.

## Compactness and density exponents

The finite analogue needs a single ordinary parent row at each final horizon which has qualifying windows at every tested scale up to that horizon, with c uniform. Parents may vary between horizons. Choose disjoint blocks as before. For each fixed index j only finitely many normalized blocks D_j⊂[0,H_j] can occur. Successive infinite subsequences and a diagonal selection give one infinite compatible list: any putative collision with the same colour multiset only involves finitely many block indices and would already occur in one finite parent. The coding proof applies unchanged.

The same reasoning with any fixed exponent alpha>0 and M_A(H)≥cH^alpha produces a B₃ row whose lower logarithmic counting exponent is at least alpha. Only the first pass with polynomial tags is needed for this claim. Consequently the supremum, over ordinary infinite B₃ rows, of the lower logarithmic exponent of their maximal moving-window counts equals the supremum of the lower logarithmic exponent of their ordinary origin counts. One inequality follows by allowing the window at zero. For the other, apply the construction at every exponent strictly below the moving-window lower exponent. This equivalence of suprema does not identify a logarithmically critical row with a positive cubic lower density row.

Guarded binary blocks have also been used in constructions of dense infinite B_h sequences. Cilleruelo and Tesoro prove an unconditional h=3 example of counting exponent sqrt(5)−2 by a different construction. Their result does not assume or establish the all-scale moving-window premise above. See https://arxiv.org/abs/1206.3087 . Here the integer coding is used to convert simultaneous moving windows of a common B₃ row into lower counts at the origin, with an explicit logarithmic cost.

The companion exact BigInt check exercises 30,096 triple decodings on both sides of data and tag boundaries. In three finite cubic-moment rows of sizes 13, 23 and 31 it exhausts all 8,211 sorted triples with repetition. The separately translated but untagged blocks lose uniqueness in each example, and the tagged outputs have exactly 8,211 distinct triple sums across the three separate checks. These finite checks test the encoding. The existence and asymptotic assertions above have written proofs.
