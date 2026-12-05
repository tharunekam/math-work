# Every modulus admits arbitrarily large compatible words on each remaining centered line

For each of the nine ratios left in CENTERED_MODULAR.md and every integer modulus M≥1, there are arbitrarily large positive integers m and nonnegative indices n,j with all four properties

    8(v²D(m)−u²m)=u²−v²,   v(2j+1)=u(2n+1),   Tₙ≡m and Tⱼ≡D(m) (mod M).

The first two equalities are exact. The witnesses depend on M. Thus even combining finitely many congruences of arbitrary moduli against the entire language of exact accepted words cannot prove emptiness on any of these lines. Proving exact equality of the triangular numbers requires more information.

## Translations from closed walks

Use physical states of the centered decimal graph, trimmed between initial digits and accepting states. On any walk reaching a vertex (a,K), the value x of its input prefix satisfies u²x≡−K modulo v². At a chosen anchor pick one actual prefix x₀ reaching it. Any other at this anchor can therefore be written x=x₀+v²h. A closed walk that emits a word W of L more digits gives h↦A h+B, with

    A=10ᴸ,   B=((A−1)x₀+value(W))/v² ∈ ℤ.

For an integer N coprime to ten, these maps are permutations modulo N. In particular each inverse map is realized modulo N by a nonnegative repetition of the same physical closed walk. Given two such maps F and G, composing F∘G with the inverse of G∘F produces a translation by

    (A_F−1)B_G−(A_G−1)B_F.

The available translations form a subgroup. If the gcd of finitely many such integers, after factors of 2 and 5 are removed, divides H, then the translations contain every multiple of H modulo N. This follows from Bézout's identity and invertibility of 2 and 5 modulo N. It also holds when N and H have common factors.

The independent verifier first rebuilds the graph by enumerating predecessors from all accepting states. For each edge s→t in the anchor's strongly connected component it spells an actual walk from the anchor to s, travels the edge, and returns from t to the anchor. It checks every digit transition in each resulting finite loop and constructs its integer affine map. The resulting pairwise determinants suffice for H=9 on eight of the nine lines and H=9999 on 5/19. The primary implementation finds the same sufficient moduli using a tree of paths from the anchor and affine changes of coordinate.

## The initial words and the global modulus

For each ratio the companion JSON supplies a concrete accepted decimal word m₀ passing through the anchor, with units digit 0, 1, 5, or 6, and an explicit s with

    Z₀=(8m₀+1)/v²≡s² (mod H).

Both implementations check these data directly. The given witness lengths range from 35 to 469 digits.

Write 8M as a product of a power of 2, a power of 5, and N coprime to ten. Insert closed walks at the anchor occurrence in this word, keeping the subsequent suffix S fixed. If S has length h, changing the anchor coordinate by t changes the terminal normalized value Z=(8m+1)/v² by 8·10ʰt. This multiplier is a unit modulo N. Because Z₀−s² is divisible by H, we can make Z≡s² modulo N. All resulting words remain accepted. If the anchor itself is at the end, every closed walk still ends with the same last digit.

All nine denominators v are coprime to ten. Every resulting word has 8m+1≡1 modulo 8, hence Z is a square modulo every power of 2. Its favorable units digit also gives 8m+1≡1 or 4 modulo 5, so Z is a nonzero square modulo every power of 5. The used elementary lifting facts follow by choosing one of a pair r and r+2^(k−1) to lift a root of an odd unit from 2^k to 2^(k+1) for k≥3, and by the invertible derivative 2r at 5. The Chinese remainder theorem now gives a positive odd w with Z≡w² modulo 8M. Set n=(vw−1)/2 and j=(uw−1)/2. Then Tₙ−m=v²(w²−Z)/8 and Tⱼ−D(m)=u²(w²−Z)/8. Both are divisible by M.

Finally a nonempty physical walk at the anchor induces a permutation of finite order modulo N. Repeating it by multiples of that order preserves the normalized value modulo N while producing arbitrarily long words. The terminal digit continues to guarantee the two decimal-prime square properties.

Reproduction from the discrepancy directory:
- python centered_all_moduli.py
- python verify_all_moduli.py
