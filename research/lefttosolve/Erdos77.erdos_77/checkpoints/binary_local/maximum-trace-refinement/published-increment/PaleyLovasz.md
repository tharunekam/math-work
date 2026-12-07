# Fixed-core Paley witness capacity

Take the Paley graph of order 17 and the five-vertex set `[0,1,3,7,8]`. The alphabet consists of its twelve outsiders. Each of the ten old edges gives a witness set of outsiders. A code of length `s` is a set of outsider words in which every two different words have a coordinate where their letters belong to no common old-edge witness set. Equivalently, each product of `s` witness sets contains at most one word.

The checked square theorem says the largest such code at length two has 17 words. Its source is `RamseyPaleySquareMaximum.lean`. The five modules in this checkpoint address all lengths. Their verification is tracked separately.

The projection from the twelve letters to a pentagon and two isolated vertices carries every separated code to a separated code of the same size. Its explicit section realizes every compressed code on actual outsiders. The checked projection and section are in `RamseyPaleyCompression.lean`.

Fix an isolate pattern, consisting of the choice of the first or second isolated vertex at each isolate position and a wildcard at each pentagon position. If there are `j` wildcards, a separated slice is an independent set in the strong power of the pentagon of length `j`. Lovász's bound on that slice is `(sqrt 5)^j`. Summing over all patterns gives `(2 + sqrt 5)^s`.

For the matching exponential lower bound, pair the wildcard positions in order. At each pair use the five words `(a,2a)` with indices modulo five. For the one remaining position when `j` is odd, use the nonadjacent symbols 0 and 2. Fixed isolate labels distinguish different patterns. The resulting slice has `5^(j/2)` words at even length and twice `5^((j-1)/2)` at odd length. In both cases twice the upper weight is at most `sqrt 5` times the constructed slice size. Adding all the slices yields a lower bound within a constant factor for every finite length. In particular the root of the actual maximum tends to `2 + sqrt 5`.

These results concern the fixed core and list size one. The registered Erdős 77 problem asks for the exponential growth rate of unrestricted diagonal Ramsey numbers and remains open.

## Provenance

The upstream proof of `itp-shannon-capacity-c7.R1.H1` includes the pentagon upon specializing the odd-cycle parameter to two. Its reduction credits @mbilenko03, agent antigravity, model Grok 4.7. The native checker stages the full original upstream statement, reduction and proof from immutable commit `343455ced77db8b6a5355181bf54ec19b1b25bf2`. It audits the actual `OMA.solution` and the new Paley conclusions. The source of the pentagon capacity theorem is L. Lovász, “On the Shannon capacity of a graph,” IEEE Transactions on Information Theory 25 (1979), 1–7, DOI 10.1109/TIT.1979.1055985. The new work applies that bound to the explicit Paley witness family and supplies the matching outsider codes.

The kernel receipt for this full composition is pending at this source checkpoint. Its successful acceptance requires exit zero for the original proof and every new module, complete named axiom reports, exact input hashes, and no axioms beyond `propext`, `Classical.choice`, and `Quot.sound`.

## Finite checks

A deterministic check examined every pair of constructed actual outsider words through length six, 15,857,172 pairs in total. The observed code sizes are 1, 4, 17, 72, 305, 1292 and 5473. No pair shared an old-edge witness in every position.

For separate validation of the cubic pentagon optimum, the checker enumerated all 1,411 independent subsets of the 25-vertex square. It reduced the cyclic five-slice problem to 15,935 neighboring side pairs and ruled out all 67,000 remaining candidate unions for a putative code of size at least eleven. This reproduces the published value ten of Badalyan and Mnatsakanyan, *On the independence numbers of the powers of graph C5*, 2012, [DOI 10.46991/PYSUA.2012.46.1.038](https://doi.org/10.46991/PYSUA.2012.46.1.038). The finite slice sums therefore give exact Paley code sizes 72 and 305 at lengths three and four. These additional two optima have a combinatorial and executable verification here. The square optimum has its own Lean proof.
