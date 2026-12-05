# Rank-sixteen strict cubic deadline 13/20

For an increasing normalized row of sixteen natural numbers, put
`D = max_i a_i/i^3`, with ranks starting at one. Translation to make the
first entry zero preserves B₃ and can only decrease D. This search asks whether
any such row satisfies D < 13/20. At rank i the inclusive integer cap is
`floor((13 i^3 - 1)/20)`.

There are 31,279 allowed increasing five-term B₃ prefixes. The checker generates
them in lexicographic order, permutes their indices by multiplication by 7919
modulo 31,279, and checks the complete seed-pool digest. Four disjoint contiguous
index ranges cover that permuted pool. Each seed is exhausted by the
previously verified C++ depth-fifteen engine with its sole rank constant
changed to sixteen. The request freezes SHA-256 digests of the base and amended
engine. Every encountered strict improvement is independently checked by
listing all 816 unordered triple sums before its new cutoff is used.

For a strictly increasing extension x, a new triple can contain one, two
or three copies of x. The first two collision tests compare x+a+b and 2x+a to
old triple sums. The value 3x exceeds all old triple sums. A collision between
two distinct new triples can be cancelled down to a collision of an old pair
with x+a, or of an old pair with 2x. Appending one common old summand then
places it in a tested case. At the empty root there is a single candidate zero.
The precise increment equivalence is also formalized in the fleet's
`FrontierInsertionIff.insert_iff`.

Each shard tightens its cutoff only after a verified witness, independently of
the other shards. Hence if a strictly sub-13/20 row exists, the least recorded
price over all completed shards is the global rank-sixteen optimum. If all
four shards finish without a witness, 13/20 is a global lower bound.
The final JSON is written only after complete contiguous coverage. Incomplete
jobs retain the next unchecked index and resume through the same workflow.
The separate neighborhood search and its upper witnesses do not contribute to
the exhaustion count.
