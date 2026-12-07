# Exact split-inclusive trace criterion for reserved upper matching

Independent W248 support, separate from active owner sources. This is a mathematical theorem and exact finite computational evidence, not a Lean verdict or a solution of unrestricted MO515077.

Let p>=7 be prime, delta nonzero, and D any subset of F_p, now allowing split and repeated characteristic roots. Consider the entire determinant-delta region whose trace belongs to D. Fix the strategy that every upper-triangular source M gets M and MS, and that each other source uses two of the three right marks I,T,T^-1. This specific strategy exists if and only if D avoids these three families of sets for every origin a and nonzero step c (all arithmetic modulo p):
- {a,a+c,a+2c};
- {a,a+c,a+3c,a+4c};
- {a,a+c,c+delta/c}.

The last set can have only two distinct elements, and must still be forbidden. This is not a classification of all possible right-mark matchings that permit S also for non-upper sources.

Proof. The upper copies M and MS are individually injective and mutually disjoint, since the latter have nonzero lower-left entry (the original lower-right diagonal unit). For c!=0, fix first column (u,c); every t in D corresponds to the unique matrix with lower-right entry t-u and upper-right entry (u(t-u)-delta)/c. Right T changes t by c. In this cycle the upper reserve blocks precisely one target, t=u, if and only if c+delta/c belongs to D: a target with lower-right zero has unique upper predecessor under S, whose diagonal entries are delta/c,c. No upper reserve blocks any other target. Thus unblocked cycles have exactly the ordinary closed radius-one neighborhood, and blocked cycles have the same neighborhood with one vertex removed. All choices of u occur independently.

The first two patterns violate two-copy Hall even without a blocked vertex: their neighborhoods have at most 5 and 7 vertices. A pair a,a+c violates Hall in the cycle u=a if c+delta/c is in D, since a blocked vertex removes one of its four neighborhood vertices. These prove necessity for the specified strategy.

Conversely, for every c with no blocked target, avoidance of the first two patterns gives the cyclic-block Hall criterion proved in the existing forbidden-patterns.cjs. For completeness, cyclic gaps between sources cannot contain consecutive 1s or consecutive 2s (the latter uses step 2c), or 1,2,1. Each two successive gaps of length 1 therefore have a gap >=3 between them. Charging each +1 in the sum of 2-gap to a separating negative contribution shows that every proper block of k sources spans at least 2k-3, and cyclic charging gives 2|D|<=p. The special case of exactly one gap 1 and no gap >=3 would require adjacent 2s or p<=3, excluded here. The closed neighborhoods of arbitrary subsets split into intervals or fill the cycle, giving the two-copy Hall inequalities.

For c with a blocked target, the third forbidden family says that there are no adjacent source positions. Every proper interval component of the closed neighborhood of a nonempty subset with k sources contains at least 2k+1 positions (two exterior endpoints and gaps >=2); if the neighborhood fills the cycle, odd p gives p>=2|D|+1. Hence deleting one arbitrary target leaves at least two targets per source in every subset. Hall gives the required labeled matching. Different first columns never collide; the upper reserves were explicitly removed. This proves sufficiency. Multiplication by any invertible L of determinant delta commutes with right marks, and quotient matchings lift to multiples of p by cancellation of the common mark, as in the prior trace work. All subsets inherit the matching. In particular any original physical superlevel contained in one of these regions has the same two-copy descent certificate as before.

## Exact optimization
The solver generates every forbidden set, including degenerate two-element sets in the third family, and enumerates every independent subset in increasing order. For each node, its remaining candidates are precisely larger unused elements individually compatible with the current independent subset; it tests every incident forbidden edge on insertion. Removing the chosen candidate from its siblings enumerates each subset once. It prunes only if the current cardinality plus all remaining candidates is strictly smaller than BOTH incumbent maxima (unrestricted and split-containing). Equality must be kept to optimize physical volume. Thus the completed search proves both maxima within the specified strategy. Here the field named mixed means split-containing (at least one trace with square discriminant, possibly zero), not necessarily both types of trace.

For trace t, there are p(p-1) matrices with c!=0, and p times the number of roots of X^2-tX+delta with c=0. Hence volume is p*(p+chi(t^2-4delta)), where chi is the quadratic character extended by chi(0)=0. Since the cyclic criterion bounds cardinality by (p-1)/2, the minimum volume of any k traces exceeds the maximum of any k-1 traces: their difference is at least p*(p-2k+1)>0. Optimizing cardinality, then total volume, therefore optimizes physical volume as well. Scaling M by a nonzero scalar takes delta to its scalar-square multiple and preserves the marks, so two determinant representatives exhaust the classes.

Reproduction (GCC C++17 and Python 3.8+):
    g++ -O3 -std=c++17 reserved_trace.cpp -o reserved_trace
    ./reserved_trace 61 > reproduced.jsonl
    diff -u reserved-optima-7-61.jsonl reproduced.jsonl
    python3 verify_reserved_trace.py reproduced.jsonl

Completed both determinant classes for every prime 7 through 61 (30 cases). An independent Python augmenting-path implementation generated all upper reserves and all physical labeled targets for both witnesses in every case, checking distinctness, determinant, actual mark action, and region cardinalities. It checked 60 witnesses and 1,467,918 marked targets. At p=61, both square classes have exact maximum 11 traces and maximum volume 40,504 matrices, attained by split-containing sets. These improve the volume over an eleven-trace nonsplit region of 40,260. This is not a claim that these are optimal when the non-upper sources can additionally use S.

Local successful source SHA-256:
- reserved_trace.cpp: 49b830080e4f85168a0da046ac9af6f634cc8e9032ff08a46e09cd482548e3cf
- reserved-optima-7-61.jsonl: b8f343538e284c6d6610e6d12ad11fe5b3d01f1d04debd52a885b0f04205cc78
- verify_reserved_trace.py: 8379fd3b5e7d9b1dbee7b2e2b773dce397bb98f2b541bc5472f2d2238b5b847d

The first draft failed compilation because of an ambiguous function name; the archived source was corrected and compiled successfully. Both final executions exited zero. No registered theorem, new upstream submission or ownership change is implied.
