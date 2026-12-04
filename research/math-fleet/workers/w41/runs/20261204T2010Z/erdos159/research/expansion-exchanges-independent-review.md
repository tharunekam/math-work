# Independent review of the expansion and exchange arguments

The integrating agent independently read the completed note, checker,
runner, raw logs, and receipt. This review binds the note with SHA-256
`b995b3420f270e5670674aab08335886f1bad6e3212c0b2092d3c4e9a0fa9110`
and receipt `d505e192a2eb04adf418c1c1b34852adf8d78412fff5fca82738029cd008d964`.
The review is independent of their author. The receipt and all source,
result, stdout and stderr hashes were replay-validated; this review did
not rerun the unchanged exhaustive computation or describe it as Lean.

## Mathematical review

The zero-supported induced graph has independence exactly z: its independent
sets are disjoint and anticomplete to J, and Z itself is a witness. Counting
the remaining classes gives the stated recurrence, with mixed support size
at least three retained as an uncontrolled term. The cross-pair packing is
valid because every pair consisting of one J root and one Z root has at most
one common neighbor. C4-freeness is used in the original graph, not inferred
for a trace graph.

For the concentration statement, `a^p-z^p >= j*a^(p-1)` follows from
`(z/a)^p <= z/a` for p>=1. The representative edge bound gives
`3j+3e <= 6j*sqrt(a)`. The explicit threshold C*a^(p-3/2)>=12 absorbs this
term. The cross-pair product threshold 4*a^(2-p)/C removes at most
C*j*a^(p-1)/4 vertices, leaving strictly more than that amount. The final
support-size implication uses x+y<=xy+1 for positive integers. The note
does not replace the growing threshold by a fixed support bound.

The neutral-exchange boundary pair budget partitions possible common
neighbors of pairs in B between A and W. Its two boundary estimates follow
respectively from q-1<=binom(q,2) and Cauchy-Schwarz. The triangle correction
in the support coupling is exact: at each b, its neighboring support sets
are disjoint, and their intersection with the old support S(b) is counted
by the stated triangle sum. The minimal-counterexample neighborhood bound
then has the direction used in the threshold inequality. No two lower
bounds are combined as an upper bound, and no disjointness between different
critical witnesses is assumed.

For the critical-witness bound t>=r^2-1, the row capacities imply degree at
most r everywhere and at most r-1 on the nonempty distinguished K if
t<=r^2-2. This contradicts at least rt total incidences. At equality, all
row and support degrees are r, K has size r-1, and the r-1 supports avoiding
K partition its complement. The affine examples realize precisely this
local equality configuration. Their perfect matchings and independent
point parts certify alpha exactly; deleting the distinguished matching
edge has the recorded larger independent witness. These graphs have order
2a and minimum degree one, and therefore are not hard counterexamples.

One qualification was corrected during review: the proposed degree route
now states 0<=beta<1, which is the range used by its displayed power-difference
bound. The proposed degree theorem itself remains unproved.

## Source and finite-evidence limits

The cited Doignon--Fiorini--Joret paper was independently opened at the
author-hosted URL in the note. Section 2.1 gives fixed-defect structural
results and the weighted critical-facet degree bound. Specializing the
relevant connected unweighted case does not yield the requested sublinear
power of alpha when the defect grows. This is an assessment of the cited
results, not a claim that all literature was exhausted.

The exact finite receipt covers 8,597 labeled C4-free graphs through order
six, 23,313 maximum sets, 16,989 primary optima, 20,784 representative
choices, 60,652 ordered neutral exchanges, and 178,198 threshold checks.
The affine examples use primes 2,3,5,7 with explicit matching certificates.
The checker source, including its imported enumeration dependencies, is
bound by the receipt. It tests the finite combinatorial claims, not the
real-power implication or existence of a hypothetical minimal counterexample.
The separate exploratory block search is explicitly outside this receipt.

No flaw remains in the reviewed hand arguments. They narrow the unresolved
mixed-support regime but do not control it. The exact Erdős 159 root remains
unproved, and this packet is neither official acceptance nor a ready
upstream submission.
