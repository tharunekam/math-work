# Fixed virtual closures for the exact direct-pole cap model

symmetric_cap_search.py reduces the number of encodings of each physical solution. It retains every non-circuit row from hybrid_any_search.py, including the exact direct pole equations, and retains all real circuit arcs. The new circuit's virtual edges are selected by one shared choice of a fixed exit-to-source permutation V. When several choices use the same pair of contracted components, one Boolean for that pair equals the sum of those choices' selectors.

Use normalized source order [low2, up0.0, up0.1, up2.0, up2.1] and exit order [sink, low1, down1.0, down1.1, down1.2]. A physical wiring W maps sources to exits. A closure V maps exits to sources. The joined graph is a single spanning circuit when V composed with W is a five-cycle.

When z=s+10, the fixed low2 bridge ends at the sink and W(0)=0. The six direct closures in triage-upper/physical-reductions.json collectively admit all 24 such physical permutations. Each admits one or two closures, versus 24 choices of unrestricted virtual matching per physical wiring. At other sinks, the twelve general closures cover all 120 physical permutations. A closure demanding a self-loop on an already complete chain is disabled. For each actual W, any V that yields a five-cycle necessarily avoids those loops, so this structural check preserves coverage. Every chain ID is registered in the circuit.

The optional --archived-only mode requires z=s+10. It uses closures (1,0,2,4,3) and (1,0,3,2,4). A Boolean on each component is propagated across chosen real arcs, with the two up2 sources and the low1 exit set to one, and the other sources set to zero. This requires low1 to be reached by an up2 source. Exhaustion of all 24 wirings fixing zero confirms that the bit condition and these two closures admit exactly the six physical wirings represented by the 30 archived upper maps. Each physical wiring has all five six-port lifts in the archive. Only use --archived-only when the scope is the archived family.

The production script checks the frozen direct-pole SHA, closure family SHA and independent mathematical-review receipt, and rechecks finite permutation coverage before constructing the model. A solver incumbent is decoded through the same independent physical cap checks. Arbitrary valid upper caps remain preserved in the default modes. The archived-only mode additionally requires all 48 finite exact replays.

```bash
python cap-search/check_symmetric_cap.py
python cap-search/symmetric_cap_search.py 90 0 10 --build-only --output cap-search/symmetric-results/direct-build
python cap-search/symmetric_cap_search.py 90 0 10 --archived-only --build-only --output cap-search/symmetric-results/archived-build
```

The controls check the source and exit indexing with an independent ten-node bipartite traversal, compare every parent non-circuit row and real circuit arc, validate the shared selector equations and virtual arc literals, and check archived coverage against the recorded physical projections. No cap search is part of these controls. Use a fresh output prefix for each solver run. Timeouts and solver infeasibility are reported as diagnostic outcomes.
