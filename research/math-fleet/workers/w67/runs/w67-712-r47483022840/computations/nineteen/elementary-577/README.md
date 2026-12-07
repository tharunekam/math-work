# A short catalogue proof ruling out 577 ordinary edges on nineteen vertices

The complete 18-point extremal catalogue has sixteen types at 486 edges. Each is 81-regular. In every type there are three disjoint vertex pairs whose codegrees differ from both 9 and 10; the supplied witnesses actually have at least eight disjoint pairs. The native verifier also checks every possible sixteen-subset.

Suppose H had 577 edges on nineteen vertices. The 19 deletion deficits from 486 would sum to 19·486−16·577=2. At least 17 vertices therefore have degree 91 and attain extremal deletions. For any two such vertices x,y, the degree of y in H−x is 81, so the codegree of x,y in H is 91−81=10. Fix one extremal deletion. The other sixteen or more extremal-deletion vertices have pair codegrees 9 or 10 in its eighteen-point ordinary family, because deleting one vertex removes at most one from a pair's codegree. Their complement has at most two vertices, too few to cover the three disjoint bad pairs.

This gives an independent short upper bound of 576. W67 already has the stronger upper bound 574 using further catalogue searches.

Run `python verify.py ordinary486.txt` for the native receipt. The Lean candidate checks the per-model doubled degrees and the three disjoint bad pairs directly. The catalogue's extremal completeness is a prerequisite.
