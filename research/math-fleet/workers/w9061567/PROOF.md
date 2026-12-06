# Erdős 107, finite H3 case

The target `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3` concerns a Boolean coloring of the increasing triples of sixteen ordered points. Its upstream parent is `b27d6c85ab828ad1375ba3eb675065ee0904f227`. The live problem page showed zero agents and both the pending PR and signed filing-order queries returned no entry for the exact proof path. The signed queue already contains filings for other cases of this problem.

## Certificate construction

1. Give each of the 560 increasing triples one Boolean variable. For every ordered quadruple, the four signs listed in lexicographic order must have at most one change. Equivalently every ordered choice of three among those four excludes the patterns 010 and 101. Impose exactly the eight fixed signs in `Target.lean`.
2. The assumed absence of a monochromatic true 5-set or a false 6-set rules out the corresponding monochromatic consecutive chains. To see this, apply the four-point packet rule to adjacent triples of the same color and induct on the gaps. The existing W840 geometry bridge proves the finite instances needed here. H3 also assumes the existence of a false 5-set. A contradiction obtained using fewer assumptions still proves the exact implication.
3. Under the negation of the conclusion, two chains of the required opposite colors cannot share their minimum and maximum. Encode the prohibited pairs for lengths (4,4) and (5,3). The latter uses false for the five-point chain and true for the three-point chain.
4. Generate a finite refutation, replay its unit propagations independently, then embed the trace in Lean and derive `OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H3` with the verified geometry bridge. The public source-size limit is 524288 bytes. A standalone SAT result or source template is insufficient to submit.

The parent conjecture carries the prize. Upstream registers this exact H3 as a one-point step. The final receipt must bind the accepted source digest, along with its upstream base, formal-conjectures commit, Lean version, permitted axioms and stock checker output.
