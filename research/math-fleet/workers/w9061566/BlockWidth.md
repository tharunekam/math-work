# Digit blocks and bounded additive representation

We work toward Erdős 28. The root concerns all asymptotic additive bases of order two in the natural numbers. This result restricts the complexity of any counterexample. The argument below is a finite combinatorial proof. The accompanying Lean modules verify the positional injection, concrete digit rectangles and the finite nondeterministic width inequality. BasisWidth.lean connects the inequality to a cofinite additive basis. The logarithmic corollaries and arbitrary position permutations below are mathematical arguments.

## Finite width inequality

Fix an alphabet of digits 0 through b−1, b ≥ 2, and a length n ≥ 1. Exactly n digits encode each integer in [0,bⁿ), with leading zeros. Let X be a nonempty accepted set. A layered digit program has one start state, accepting terminal states, and one layer per digit. Labeled transitions can depend on their layer, on n, and on the current state. Nondeterminism is allowed. Its width W ≥ 1 bounds the number of states in each intermediate layer. Each digit is read exactly once. First assume the natural positional order, in either direction.

Write M for the largest number of **ordered** representations of a single integer as x+y, with x,y in X. Split n positions into t ≥ 1 nonempty consecutive blocks of length at most r. Put q=bʳ and s=⌊log₂ M⌋. Then

    |X|² ≤ W^{2(t−1)} (2q−1)^s M.                                  (1)

Fix the t−1 boundary states of an accepting computation. For each block let Dᵢ be the set of integer digit-block values that take its initial state to its final state, allowing any accepting terminal state on the last block. The words compatible with this profile form a Cartesian product of the Dᵢ. Concatenating separately chosen paths gives an accepting path. Profiles with a missing factor can be discarded. There are at most W^{t−1} profiles. Some profiles may overlap.

For a nonempty profile, let mᵢ be the highest ordered sum multiplicity of Dᵢ. Choose a maximizing local sum in each factor. Concatenating any one representing pair per block gives a pair of full words in the profile. All resulting pairs have the same integer sum by positional linearity. Distinct tuples of local pairs give distinct ordered full pairs by uniqueness of the fixed-width digit expansion of each operand. Carries in addition do not affect either assertion. Hence ∏mᵢ ≤ M. Every factor of size at least two has mᵢ ≥ 2 by swapping its two distinct digits. Their number j is at most s. In each such factor, |Dᵢ|² ordered pairs are distributed among at most 2q−1 possible integer sums. Thus |Dᵢ|² ≤ (2q−1)mᵢ. A singleton factor has size and multiplicity 1. Multiplication gives |profile|² ≤ (2q−1)^j M. Summing the cardinalities over profiles gives (1).

For any prescribed permutation of the n digit positions, form the blocks in *reading* order. Use the vector of coordinatewise digit sums as the local sum, with at most (2b−1)^r possibilities. Equal vectors determine equal integer sums, including when the positions are separated. The same counting proof gives (1) with 2q−1 replaced by (2b−1)^r. The order may vary with n.

## Consequence for an asymptotic basis

Let [N₀,∞) lie in A+A. For X=A∩[0,bⁿ), each integer in [N₀,bⁿ) is represented inside X, since the addends are nonnegative. Therefore |X|² ≥ bⁿ−N₀. Take bⁿ ≥ 2N₀ and let

    r = max(1, ⌈4 log_b W⌉),      t = ⌈n/r⌉.

Use blocks of length at most r even when r>n. Since (t−1)r<n, we have W^{2(t−1)} ≤ b^{n/2}. Taking base-two logarithms in (1) gives

    log₂ M ≥ (n log₂ b / 2 − 1) / (r log₂ b + 2).                   (2)

For arbitrary read order the denominator r log₂(2b−1)+1 suffices. In particular, width exp(o(n)) along any unbounded sequence of lengths forces unbounded ordered sum multiplicities. The witnessing sums tend to infinity along a subsequence because a fixed natural number z has at most z+1 ordered nonnegative representations. Conversely any asymptotic basis with a globally bounded representation count requires exponential width at every sufficiently large length, even with nondeterminism and length-dependent read-once orders. Bounded limsup also gives global boundedness, as each individual count is finite.

The regular-language case already appears in the automatic-sets literature. The model above allows unrelated programs at successive lengths and growing width. The proof of (1) uses only the rectangular cover and positional addition. No priority claim is made for this argument. The full conjecture supplies no upper bound on the width of membership programs. Establishing a bound of the required strength from the additive hypotheses, or excluding the high-width case by a different argument, remains open.

## The exponent for a single profile

For an odd prime p put D={2px+(x² mod p): 0≤x<p}. Equality of two pair sums determines x+y as an integer, since the two residues add to less than 2p. Taking the residual sum modulo p gives x²+y² modulo p. Together these determine xy modulo p, using that 2 is invertible. Thus they determine the unordered pair as the two roots of a monic quadratic over the field of p elements. D has maximum ordered multiplicity two. For q ≥ 4p², adding two elements of D gives no carry in radix q. The box D^j then has size p^j and maximum ordered multiplicity exactly 2^j. Taking q of order p² shows why the q^{j/2} scale in the single-profile estimate matters. This example addresses only the profile estimate.

## References

The exact catalog signature is in [Formal Conjectures at the upstream pin](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/28.lean). The regular-language predecessor is Theorem 74 in [Sparse Automatic Sets](https://dspacemainprd01.lib.uwaterloo.ca/server/api/core/bitstreams/a97580ef-1d3d-4237-afab-fc39bc8256e0/content).

Conditioning a space-bounded path on its boundary states is a classical decomposition. Section 3 of Kamp, Rao, Vadhan and Zuckerman, [Deterministic Extractors for Small-Space Sources](https://homes.cs.washington.edu/~anuprao/pubs/small-space.pdf), uses it for distributions. Here the path supports give a cover and the equal-sum multiplicities bound the size of each Cartesian product.
