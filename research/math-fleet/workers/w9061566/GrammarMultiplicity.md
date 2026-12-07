# Sharper multiplicity bound for context-free digit languages

Let a Chomsky-normal-form grammar with g ≥ 1 nonterminals describe exactly a nonempty set X among the n-digit base-b words, padded to fixed length. The grammar can vary with n. Write M for the greatest ordered sum multiplicity of X. For n ≥ 1, r ≥ 2, and h=⌊n/r⌋, put

    C = binom(n+2h,2h) (1+4g)^h.
    |X|² ≤ C² (2b−1)^{2r⌊log₂ M⌋} M.                              (1)

Use the cuts in SeparatorAndGrammarBounds.md and drop any mark on the root. The ≤h marked proper intervals are laminar: their interiors are disjoint or one contains the other. Their half-open endpoints lie among 0,…,n. Two distinct parse-tree nodes in a binary CNF tree, with each terminal production treated as a leaf, cannot have identical nonempty spans. For k marks, record the sorted multiset of 2k endpoints, the open/close string describing their matching, and the k nonterminal labels in opening order. At a position shared by disjoint spans, close ending intervals before opening new ones. For tied openings open the outer interval first, and for tied closings close the inner interval first. Stack matching then reconstructs every interval from this data, even with repeated endpoints. There are at most binom(n+2k,2k) multisets, 4^k open/close strings and g^k lists of labels. The binomial coefficient increases with k. Since the sum of (4g)^k for 0 ≤ k ≤ h is at most (1+4g)^h, there are at most C records. The context-splicing argument applies to each record with at most 2r free digits per factor. The coordinatewise rectangle inequality now gives (1).

Here are explicit uniform constants. If h≥1 then n<(h+1)r≤2hr. The bound binom(a,d)≤(ea/d)^d yields C≤Q^h for Q=(1+4g)e²(1+r)². For h=0 the same inequality holds with both sides equal to one. Choose L=log₂(2+g), r=⌈128L⌉. Then r+1≤256L and

    log₂ Q ≤ (2+L) + 3 + 16+2log₂ L ≤ 21+3L ≤ r/4.

Thus C²≤2^{n/2}≤b^{n/2}. For an asymptotic basis, if bⁿ≥2N₀ then |X|²≥bⁿ/2. Substitution in (1) gives

    log₂ M ≥ (n log₂ b/2−1)/(2r log₂(2b−1)+1).                    (2)

For a fixed grammar, for every sufficiently large cutoff bⁿ there is a sum below 2bⁿ whose multiplicity is at least (bⁿ)^c for a constant c>0 depending only on b and the grammar. More generally log₂ M is bounded below by a constant times n/(1+log₂ g) for fixed b and sufficiently large n. This sharpens the earlier n/log n consequence for fixed grammars by counting nested endpoints jointly. It leaves general additive bases unrestricted.

## Relation to fixed-grammar results

For a single fixed grammar the polynomial-in-cutoff multiplicity conclusion also follows from the classical boundedness criterion of Ginsburg and Spanier. A bounded language has only polynomially many words up to length n, which is incompatible with a basis's square-root prefix growth. For a reduced grammar generating an unbounded language, there is a productive nonterminal with two self-embeddings whose left contexts or right contexts fail to commute. Composing the embeddings in the two possible orders gives distinct alternatives with the same left length and the same right length. Nest k such choices inside a fixed reachable and productive context. The resulting 2^k equal-length words are distinct, and each word paired with its complementary choices gives the same coordinatewise digit sum. Their integer sum has at least 2^k ordered representations. The lengths form an arithmetic progression, yielding a polynomial lower bound for the maximum over sums up to each large cutoff. The finite count in (1) also applies when each length has its own grammar, with the explicit dependence on its number of nonterminals.

See Ginsburg and Spanier’s Theorem 5.1 as reproduced in Bridson and Gilman, [Context-Free Languages of Sub-exponential Growth](https://doi.org/10.1006/jcss.2001.1804). Filmus’s [Lower Bounds for Context-Free Grammars](https://www.sciencedirect.com/science/article/pii/S0020019011001712) gives related parse-tree counting methods.
