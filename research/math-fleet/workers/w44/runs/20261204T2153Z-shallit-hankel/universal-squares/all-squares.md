# Every square is an aligned inflation of 22

Let a be the fixed word of σ: 1→12, 2→23, 3→14, 4→32 starting from 1, with zero-based indices. An occurrence of a square of half-length p at k means a[k+i]=a[k+p+i] for 0≤i<p.

**Theorem.** The complete set of such pairs is

`{(k,p)=(2^m s,2^m) : m≥0 and a[s]=a[s+1]=2}`.

In particular every square occurrence is followed by a letter different from its first one, so the word has no overlap of the form bVbVb. In conjunction with dyadic-circulant.md this proves full-size nonsingularity at both contained shifts for every square in the word.

**Facts about the images.** The first-child map L has values (1,2,1,3), and the second-child map R has values (2,3,4,2). Thus a 1 always appears at an even position and a 4 at an odd position. A subword occurring at both parities uses only 2 and 3. The longest run using only 2 and 3 has length at most 5. To see the bound, inspect the four aligned eight-letter blocks

| Parent | σ³(parent) |
|---|---|
| 1 | 12232314 |
| 2 | 23141232 |
| 3 | 12231423 |
| 4 | 12322314 |

Each contains 1 or 4 and its internal runs have length ≤5. Any run crossing a boundary consists of a suffix of length ≤3 and a prefix of length ≤2.

The legal adjacent pairs are 12,14,21,22,23,31,32,41,42. They can be verified by taking the four two-letter images and closing under the map ij↦R(i)L(j). All nine occur at depth five. Every 22 is followed by 3: if its start were even it would be one of the four images, which 22 is not. Its second 2 is therefore the first letter of σ(2)=23, since L has a unique preimage of 2. Consequently σ^m(22) at its aligned position is followed by 3 when m=0 and by 1 otherwise, because L^m(3)=1 for all m≥1. Its first letter is always 2, and its last is R^m(2), one of 2,3,4. If m≥1, any preceding letter ends an m-block; hence it cannot be 1.

**Proof by strong induction on p.** For p odd, the two copies of the same half have opposite starting parities. Each symbol of the half therefore lies in {2,3}. The whole square has length 2p≤5, whence p=1. The only repeated adjacent letter in the legal set is 2, giving 22. Conversely each stated aligned inflation occurs by construction.

Suppose p=2q. At an even starting position the boundaries align with letter images. Distinct parents have distinct ordered images, so a square decodes to a square of half-length q, at starting position k/2. The induction hypothesis gives the stated form.

For an odd starting position k=2s+1, walking along the two equal substrings and decoding their q−1 complete interior images gives the parent factor

`x A y A z`, where |A|=q−1, R(x)=R(y), and L(y)=L(z).

These formulas also hold for q=1 with A empty. If x=y, then xAxA is a parent square. By induction it starts in 2. Since y=2 and L(y)=L(z), one has z=2 as well. The parent square is followed by its first letter, contradicting the facts above. If x≠y and y=z, then AyAy is a parent square, preceded by x and ending in y. The only distinct letters with equal R are 1 and 4. The last letter of the parent square cannot be 1, so y=4 and x=1. A square ending in 4 is an inflation of positive depth, whose preceding letter cannot be 1. This again contradicts the preceding facts.

There remains x≠y and y≠z. The R-collision is {1,4} and the only L-collision is {1,3}; therefore (x,y,z)=(4,1,3). Since 4 and 1 occur at opposite parities, q must be odd. The two occurrences of A also have opposite parities, hence A uses only 2 and 3; thus q≤6. It suffices to check q∈{1,3,5}. Here are **all** possible factors beginning with 4, having 1 in position q and ending in 3 in position 2q:

| q | Candidates |
|---:|---|
| 1 | none |
| 3 | 4231223 |
| 5 | 41232122323, 42314123223 |

None has equal two copies of A. The table is a constant finite check independent of the conjectured determinant orders: form σ⁴(ij) for the nine legal pairs, and read the length-(2q+1) factor at offsets 0 through 15. Those offsets are complete because every such factor has length ≤11, fits in a consecutive pair of aligned 16-letter blocks, and every legal pair occurs. The accompanying standalone script regenerates the table. This rules out an odd starting position and completes the induction. ∎
