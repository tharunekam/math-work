# The root is unchanged for triple sums required only to intersect

Call $A\subseteq\mathbb N$ a $B_3^+$ set if every equality of two triple sums, **allowing repeated entries within either triple**, has at least one value occurring on both sides. This is the convention in [Timmons, *Upper and lower bounds on $B_k^+$-sets*](https://arxiv.org/abs/1306.4941). The stronger ordinary $B_3$ condition requires equality of the full multisets. The weaker $B_3^*$ condition forbids an equality on six distinct entries.

Every finite or infinite $B_3^+$ set $A\subseteq\mathbb N$ has an ordinary $B_3$ subset $B$ with
\[
                          |B\cap[0,N]|\ge |A\cap[0,N]|/310
                          \qquad\text{for every }N .
\]
Indeed $B_3^+$ implies $B_3^*$, so [PrefixPreservingWeakThinning.md](PrefixPreservingWeakThinning.md) gives a set with this counting bound and full $B_2$ uniqueness. For any two equal triples in this subset, $B_3^+$ supplies a shared entry. Cancel one occurrence from each side; equality of the resulting pair multisets is exactly $B_2$. Reinserting the canceled entry yields equality of the triples, including all multiplicities.

Consequently Erdős 41 is equivalent to its version for infinite $B_3^+$ sets: a counterexample in the larger class would retain positive lower cubic growth after the one fixed prefix-preserving thinning. An ordinary counterexample belongs to that class automatically.

The two-sheet construction used in [WeakSupportGapRootEquivalence.md](WeakSupportGapRootEquivalence.md) actually gives a $B_3^+$ set when the base is $B_3$. For $A=\{4b,4b+1:b\in B\}$ equal triples have identical underlying base multisets and equal numbers of high sheets. Align the three base occurrences between the two sides. If the two actual value sets were disjoint, the two bits in each of the three matched pairs would be complementary. The total number of high sheets across both triples would be three, contrary to equal high-sheet counts. This parity proof also covers triples with repeated entries on the same side.
