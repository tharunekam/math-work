# Rectangle covers for tree decompositions and context-free grammars

Fix a base b ≥ 2. At digit length n use leading zeros, so X is a subset of [0,bⁿ). Write M for its maximum ordered sum multiplicity and s=⌊log₂ M⌋. Assume X is nonempty. The results below are mathematical proofs. Their verification is separate from the companion Lean lemmas.

## A partition that may change from one rectangle to another

Suppose X is covered by H rectangles contained in X, each of which is a product of independent sets of digit strings on disjoint coordinate blocks. Each rectangle may have its own partition. Suppose each nonconstant block uses at most d coordinates. Then

    |X|² ≤ H² (2b−1)^{ds} M.                                         (3)

For a block with k ≤ d digit positions, any coordinatewise sum of two block words belongs to an alphabet of size at most (2b−1)^k. A maximizing sum vector has multiplicity m ≥ 2 for any nonconstant block, since reversing two different words gives a different ordered pair. Across a rectangle the product of the maximizing multiplicities is at most M: all concatenated pairs have a common integer sum, and their first and second operands determine their constituent words. The number of nonconstant blocks is at most s, and the square of the size of each such block is at most (2b−1)^d m. Singleton factors contribute 1. Multiplying, then taking the union bound over rectangles, proves (3).

## Existential constraint descriptions

Encode membership in X by a finite constraint satisfaction problem on the n input digits and any number of auxiliary variables. An input belongs to X exactly when it extends to a satisfying assignment. All domains have size at most D ≥ b. Form the primal graph by joining two variables that occur in a common constraint. If deleting a set K of variables leaves each connected component with at most r input digits, then

    |X|² ≤ D^{2|K|} (2b−1)^{rs} M.                                   (4)

Indeed, fix values on K. Constraints entirely inside K either hold or discard the assignment. Every other constraint involves variables of only one remaining component together with fixed values. Satisfying assignments and their projections onto the input digits therefore combine independently across components. Fixed input digits are singleton blocks. There are at most D^{|K|} assignments on K. Equation (3) applies.

If the primal graph has a tree decomposition of width w, there exists such a K of size at most (w+1)⌊n/(r+1)⌋, for any integer r ≥ 1. Root the finite decomposition tree and assign each input digit to one bag containing it. Process bags from leaves to root, tracking the number of assigned digits connected to the current bag after previous cuts. If the weight at a bag exceeds r, mark it and pass weight zero to its parent. Each mark removes at least r+1 previously unremoved units of weight. Each unmarked component has total assigned weight at most r, as seen when its highest node is processed. Put in K all variables in the marked bags. The bags containing any variable outside K lie in one unmarked component by connectedness of its occurrences. Adjacent primal variables appear together in a bag; consequently each surviving connected component of the primal graph has its inputs assigned within a single unmarked tree component. This proves the size assertion, including decompositions with auxiliary-only branches.

In particular, for fixed b,D and a putative order-two basis with bounded representations, its length-n membership relation has no bounded-domain existential constraint encoding of treewidth o(n), even along a subsequence. To see this take a fixed global multiplicity bound M≥2, put s=⌊log₂ M⌋, and choose r=⌊n log₂ b/(2s log₂(2b−1))⌋ at sufficiently large n. Coverage forces |X|²≥bⁿ/2. Equation (4) then forces |K| ≥ (n log₂ b/2−1)/(2 log₂ D), while the number of marked bags stays bounded independently of n. Thus w grows at least linearly. No bound on the number of auxiliary variables was used.

## Context-free grammars that may depend on length

Suppose a Chomsky-normal-form grammar with g nonterminals generates precisely the accepted inputs among words of length n. The grammar may be ambiguous and may change with n. For any integer r ≥ 2,

    |X|² ≤ (1+g n²)^{2⌊n/r⌋} (2b−1)^{2rs} M.                         (5)

Take any parse tree for an accepted word. Each terminal digit carries unit weight. Working upwards, record an occurrence of a nonterminal whenever its remaining descendant weight reaches r; pass zero instead of its weight to its parent. A binary node combines two weights strictly below r, so each cut piece contains between r and 2r−2 terminal digits outside lower cuts. The root piece, if it was not cut, has fewer than r. There are at most ⌊n/r⌋ recorded occurrences. Record for each its nonterminal and its interval of terminal positions. CNF parse trees of nonempty words have no proper ancestor with the same interval, treating a terminal production as a single leaf node. Thus these intervals determine their nesting. The root nonterminal and interval are fixed separately. A canonically ordered, padded list of these data has at most (1+g n²)^{⌊n/r⌋} possible values.

For each occurring list take the possible contexts for every marked interval and the root, using its maximal proper marked intervals as holes of specified nonterminals and lengths. One can splice any choices of these contexts into a valid parse tree: labels match at all holes and lengths preserve every listed position. Consequently the product of the projected context fillings is contained in X and covers every word giving that list. Each free coordinate block consists of that piece's digits outside its holes and has size at most 2r−2. It is immaterial whether splicing makes the bottom-up rule choose exactly the same marks. The result is generated by the grammar, which suffices. An optional mark at the root can be dropped; the root block then has the same allowed bound. Apply (3) with d=2r to get (5).

For an asymptotic basis, let r=max(2,⌈8 log_b(1+g n²)⌉). Then the profile-count term in (5) is at most b^{n/4}; using |X|² ≥ bⁿ/2 gives

    log₂ M ≥ ((3/4)n log₂ b−1)/(2r log₂(2b−1)+1).

In particular, log(g)=o(n) along an infinite sequence forces unbounded representations. A fixed grammar yields M ≥ 2^{Ω(n/log n)}. The counting statement is finite and requires no consistency between successive grammars. For an ordinary fixed grammar allowing only canonical representations, one may first form the context-free language padded with leading zeros, handling zero separately.

These results do not establish a width or grammar bound for a general additive basis. They give necessary conditions on any counterexample at every sufficiently large digit length.
