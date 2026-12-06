# Earlier work on sparse halves for Vega graphs

The 2024 LAWCG proceedings record a result of César A. S. Bispo, Walner Mendonça, Guilherme Oliveira Mota and Roberto Freitas Parente on graphs homomorphic to a Vega graph after a vertex deletion. Their page-42 abstract states the result using “some vertex” and sketches a reduction to a blow-up of an Andrásfai graph. Bispo’s USP dissertation, defended on 30 October 2024, describes two results for certain Vega graphs. The exact deletion set in the detailed dissertation theorem has not been verified here. Treat the numerical and Lean work in this repository as independent, auditable certificates, with prior mathematical coverage retained where applicable.

- Bispo, Mendonça, Mota and Parente, *Erdős sparse halves conjecture for blow-ups of Vega graphs*, 11th Latin American Workshop on Cliques in Graphs, October 2024, printed p. 42. [Conference proceedings](https://www.lawcg.mat.br/lawcg24/LAWCG2024-annals.pdf#page=42)
- César Augusto dos Santos Bispo, *Metades esparsas em grafos livres de triângulos*, Universidade de São Paulo, defended 2024, deposited 2025. [Dissertation record](https://doi.org/10.11606/D.45.2024.tde-21082025-115625)
- Tomasz Łuczak, Joanna Polcyn and Christian Reiher, *Andrásfai and Vega graphs in Ramsey–Turán theory*, Journal of Graph Theory, §4.1. [Definition of the Vega graphs](https://doi.org/10.1002/jgt.22682)

## Identification and the quantifier on the deleted vertex

The registered 16-vertex graph is exactly the complete $i=3$ Vega graph in the notation of Łuczak, Polcyn and Reiher. The first eight labels are the Andrásfai core. The other eight are, in order, the six-cycle $a,v,c,u,b,w$ and the adjacent vertices $x,y$. Substitution in the published definition recovers all 41 registered edges.

It also embeds into the complete $i=4$ Vega graph. In the corresponding 19-vertex labeling the images are $0,1,2,4,5,6,8,9,11,12,13,14,15,16,17,18$. Thus the registered graph lies inside each of the three larger graphs formed by deleting labels 3, 7 or 10. Separate exhaustive checks find homomorphisms after deleting any of the eleven larger core vertices. Deleting any of its eight external vertices instead gives no such homomorphism. The explicit positive maps and search results are in `vega3-into-vega4.json`.

This distinguishes two possible scopes for a vertex-deletion theorem. Coverage of an appropriate larger core deletion would imply a sparse half throughout the registered graph. Coverage of a specified external deletion alone requires a separate argument. No claim of a new full-support theorem, or that a previously announced theorem has a stronger quantifier, follows from the abstract alone.

A finite blow-up theorem for a given template applies to arbitrary normalized real weights on that template. First take rational weights with a common even multiple as the blow-up order. Divide the selected class sizes by the order. The unordered edge bound $n^2/50$ becomes the ordered cost bound $1/25$. For real weights take a rational approximation within the relevant support and a convergent subsequence of the selected half vectors in the compact cube. Feasibility, total mass and the energy bound pass to its limit. The existing finite-coordinate rounding step recovers the registered mask and pivot.

## Both ten-vertex representatives

For each possible choice of the removed vertex in the 16-vertex Vega graph, the companion data provide explicit homomorphisms from both ten-vertex representatives to the resulting fifteen-vertex graph. The 32 maps use all sixteen possible deletion choices for each template. Their 528 edge checks are individually replayable by `node verify-both-representatives.mjs`.

It follows under even the reading in which the deleted vertex depends on the chosen Vega graph that the conference announcement covers these two ten-vertex statements. Pick the deletion for which the announced theorem holds and then choose the corresponding explicit map. A blow-up of either ten-vertex graph is homomorphic through this map to the allowed deletion. Rational approximation as above yields the full real-weight assertion for both representatives. The computational certificate totals and separately verified Lean declarations measure independent proof and formalization progress on these statements. They do not measure how many of the assertions were new to the literature. The original sixteen-vertex full-support case still needs a different argument or a verified stronger deletion theorem.
