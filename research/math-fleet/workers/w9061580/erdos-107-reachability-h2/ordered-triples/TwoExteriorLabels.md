# Two exterior labels and a fifteen-label construction

Assign either sign to every increasing triple. A chain has one sign when all its consecutive triples have that sign. Assume there is no positive five-chain, no negative six-chain, no positive and negative four-chains with the same endpoints, and no positive triple with the endpoints of a negative five-chain. Chain lengths count labels. The signs are arbitrary.

## Endpoint lemma

Suppose a positive four-chain and a negative five-chain have endpoints x,y. Then x is the first label or y is the last label.

Write the chains as x,p,q,y and x,u,v,w,y. Suppose a<x<y<b. The two interior lists may overlap. No step below compares an interior label from the first list with one from the second. Concatenation of two triple names in the argument always denotes an increasing chain.

1. The long-chain bounds give axp and qyb negative, and axu and wyb positive.
2. The four/four condition against xpqy forces uvy and xvw positive. Otherwise xuvy or xvwy would be a negative four-chain. The three/five condition against xuvwy forces xpy and xqy negative.
3. The chains axpy and xqyb are consequently negative. Applying four/four to auvy and xvwb gives auv and vwb negative.
4. Now auvw is negative, so axuw cannot be positive. Since axu is positive, xuw is negative. Likewise uvwb is negative, so uwyb cannot be positive. Since wyb is positive, uwy is negative.
5. The negative chain xuwy now contradicts the positive chain xpqy.

For any two labels in the interior of the whole order, let P and N be the respective maximum positive and negative chain lengths with those endpoints. A two-label chain has both signs. The conclusion gives P+N≤7. Indeed a larger sum would require the forbidden lengths (4,4), (3,5), or (4,5); the last is covered by the new lemma even when a chain cannot be shortened while retaining its two endpoints.

The exterior hypothesis is necessary. On the labels 0,1,2,3,4 precisely 013,023,124,134 are positive, with every other triple negative. The chains 0134 and 01234 have opposite signs. The verifier constructs its word directly from this set and tests all four restrictions. In the archived 873 feasible fifteen-label reversal representatives, exactly eighteen have a four/five pair. The included replay reads their literal tables and checks the entire census. This does not count all fifteen-label tables.

## A four-block extremizer

Use four consecutive blocks of sizes 5,4,3,3. All triples internal to the first and last blocks are negative. Those internal to either middle block are positive. For a triple meeting two or more blocks, inspect the first block that it meets. If that is the five-label block, its sign is positive exactly when two of the three labels belong to that block. If it is either middle block, its sign is positive exactly when just one label belongs to that block.

This gives fifteen labels using only the sizes, four internal signs and the stated cross-block rule. The following calculation both verifies the construction and proves the matching upper bound for every recursively split table of this kind.

At a binary split into two nonempty consecutive suborders, choose a sign for triples taking two labels on the left and another for triples taking two on the right. Either sign can be chosen in either position, independently at every split. A one-label suborder has maximum lengths (1,1). Write (p,q) and (r,s) for the maximum positive and negative lengths in the left and right suborders. Both suborders must already satisfy the four restrictions. The table gives the new maximum lengths and the extra common-endpoint test.

| Two left, two right | Positive maximum | Negative maximum | Extra test |
|---|---:|---:|---|
| +,+ | p+r | max(2,q,s) | None |
| −,− | max(2,p,r) | q+s | None |
| +,− | max(p+1,r) | max(q,s+1) | p+s≤5 |
| −,+ | max(p,r+1) | max(q+1,s) | r+q≤5 |

Keep only rows whose maxima are at most 4 and 5. For equal crossing signs, a chain of the other sign spanning the cut has at most two labels. Chains of the common sign concatenate freely. For the third row, a positive chain spanning the cut takes one label on the right, while a negative chain spanning the cut takes one on the left. Choose the first endpoint of a longest positive left chain and the last endpoint of a longest negative right chain. This pair simultaneously attains the two crossing maxima p+1,s+1. Shortening an internal chain from its free end gives each intermediate length down to two on the crossing chains. The two endpoint restrictions are therefore exactly the extra test displayed after enforcing the global maxima. Reversing the orientation gives the fourth row.

The maximum number of labels for each exact pair (P,N) follows by adding child sizes for these four rules. Dashes denote unattainable pairs.

| P / N | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|
| 1 | 1 | — | — | — | — |
| 2 | — | 2 | 3 | 4 | 5 |
| 3 | — | 3 | 6 | 10 | 11 |
| 4 | — | 4 | 10 | 14 | 15 |

One can check the displayed table as a finite inductive upper invariant against every pair of states and each of the four split rules. The verifier does that check and constructs a realizing tree at each finite entry. The three splits in the four-block example successively join (3,2) with (2,3) to obtain (3,3) on six labels, (4,2) with this six to obtain (4,3) on ten, and (2,5) with the ten to obtain (4,5) on fifteen.

The unrestricted upper bound for arbitrary triple signs has its separate RUP proof in [Results.md](Results.md). The split calculation gives an elementary upper bound for this subclass and an elementary lower bound for the unrestricted problem.
