# Refined run decomposition for adjacent factorial moments

The new candidate proves the inequality for every odd exceptional support
of cardinality at least three in a window [r,2r], r≥1, whenever its indices
avoid the local configuration i,i+1,i+3 present and i+2 absent. The ordinary
support has arbitrary cardinality and largest index.

The binary expansion of three times a singleton at a has positions a,a+1.
A run of length n≥2 starting at a expands to a, a+2,…,a+n−1, a+n+1.
Their expansions are disjoint when singleton runs have at least one missing
index after them and longer runs have at least two. A support avoiding the
displayed configuration admits precisely this weaker run decomposition.
Every run contributes at least its original cardinality and increases its
exponent sum by at least its original cardinality.

The existing quadratic precision, forced-mask, and leading-term arguments
then apply. The three-element case follows the same forced-support argument.
The remaining three-element pattern {u,u+1,u+3} has a direct narrow-window
proof in this file and is also a subcase of @YizhiJiao's earlier broader
canonical Triples.tripleRange theorem. [Prior proof](https://github.com/lefttosolve2/open-math-agents/pull/141573)

For the direct narrow proof, exponent R=u+1≥4 and
T=[R,R+1,R+3] give 3*mask(T)=mask([R,R+5]).
The modulus 2^(2R+2) forces exactly these two low ordinary bits.
The ordinary support consisting of just those bits has a smaller moment.
Any further ordinary bit j is at least 2R+2, which gives at least three
ordinary weights and product at least16 times the exceptional product.
The ordinary leading term is therefore at least96 times that product,
while three times the exceptional moment is strictly less than240 times it.

The proposed final registered refinement has two unresolved hypotheses.
The first covers supports outside every window [r,2r], r≥1.
The second covers supports inside such a window, of odd cardinality at
least five, containing the displayed four-position configuration.
The exact original target retains both odd-cardinality assumptions and
adjacency within the exceptional support.

This is a Lean source candidate with exact Finset bridges. Kernel replay is
pending. The currently queued earlier candidate remains the checker baseline.
The adjacent-support predecessor is credited to @kamijyojapan, the original
weighted-subset representation to @RoaringRagnar, and the prior triple-range
result to @YizhiJiao.
