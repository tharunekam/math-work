# A uniform bandwidth bound for moving between two Sidon rulers

Let X and Y be integer Sidon rulers, each with k ≥ 1 marks in [0,N]. Then X can be changed into Y in at most 2k one-mark translations, each intermediate ruler staying inside [0, max(N,(2k−1)³+(2k−1))].

For an n-mark Sidon set C write F(C) for the integer coordinates that cannot be adjoined to C as a distinct new mark while preserving the Sidon property. A bad coordinate is either an old mark, an integer midpoint of two different old marks, or an old sum a+b minus an old mark c with c distinct from both summands. These exhaust the possible new equal pair sums, since an equality with the new mark on both sides cancels, apart from the midpoint case. Counting choices with a=b and a<b separately bounds the size by

    |F(C)| ≤ n + binom(n,2) + n(n−1) + binom(n,2)(n−2) = (n³+n)/2.

For n=1 the term containing n−2 is zero. Starting with an empty buffer B, repeatedly adjoin a point outside F(X∪B) and F(Y∪B). These two Sidon sets have equal size n ≤ 2k−1. Together the forbidden coordinates occupy at most n³+n sites. A legal choice therefore exists in the fixed interval [0,(2k−1)³+(2k−1)], including both endpoints. Induction constructs k buffer marks disjoint from X and Y, with X∪B and Y∪B both Sidon. Replace the marks of X by the marks of B one at a time. All intermediate sets lie inside X∪B. Replace the marks of B by the marks of Y in the same manner.

This theorem makes the two-piece construction capable of reaching any prescribed target, even when each moved piece must be a singleton, if a cubic temporary span is allowed. For a k-mark ruler the Erdős problem asks for a final span near k², and the argument requires a target ruler before it starts. It therefore supplies neither a uniform near-square span nor an improvement to the prime-gap exponent. The order-eight experiment measures the much smaller temporary span achievable in one instance.
