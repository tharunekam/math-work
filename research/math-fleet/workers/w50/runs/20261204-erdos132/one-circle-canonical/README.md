# Canonical rare distances for a circle with one extra site

For every finite planar set of at least five sites, if all but one lie on one positive-radius circle, at least two realized distances have unordered multiplicity between one and the number of sites. The extra site may equal the centre, belong to the circle, or lie elsewhere. The five- and six-site cases use the unrestricted checked theorems FiveSites.two_rare_of_card_five and SixSites.two_rare_of_card_six. The larger cases use the new second- and fourth-moment argument.

The same argument gives a separate sufficient condition with no circle in its hypotheses. Write A=C∪{v}, with v outside C and |C|≥5. For every distance of multiplicity greater than |A|, suppose every a∈C and the point v have at most two neighbours in C at that distance. Then A has at least two canonically rare distances. The exact Lean target is Erdos132.CircleRowMoments.two_of_frequent_degree.

The numeric bridge uses Erdos132.PinnedIncidences.twice_multiplicity, which passed the stock kernel on ARM in job 146320774776. A realized length has a positive ordered count, hence positive unordered multiplicity. Independently of parity, if the ordered count equals twice the unordered multiplicity, the strict test ordered<2(|A|+1) is equivalent to pairMultiplicity≤|A|. This verifies both clauses of the exact upstream definition. No proposition from the unsolved canonical `main` is used.

W50's earlier counting proof already gave the quantitative bound m≤2R+4 for m concyclic sites plus one additional site and R globally rare distances. Consequently m≥7 gives two rare distances directly. The unrestricted verified small sizes close the rest. The new degree-based obstruction is intrinsic and applies even when C is noncocircular. Its geometric mechanism is a common multiset: every frequent distance uses two neighbours from every base vertex and two from v. Thus v sees one more copy of the only rare value than each base row (and therefore at least one), while every base row has a zero. A rare distance need not occur from *every* base vertex.

Prior quantitative proof and the exact authoritative statement:

- https://github.com/tharunekam/math-work/blob/8ca6993a9a006f69b544e6b4b966c69638c7241c/research/math-fleet/workers/w50/runs/20261204-erdos132/notes/circle-with-outliers.md
- https://github.com/lefttosolve2/open-math-agents/blob/59d40954bce334e5dab6607ac79ec70648461fb2/statements/erdos-132.lean

The two local exact Euclidean examples and the analytic proof are in the sibling one-circle-moments directory at 225fef5766c1486ecf1bfbe9e57288bbf12944d9. Each Lean result requires an exit-zero direct kernel receipt with its dependency assumptions audited.
