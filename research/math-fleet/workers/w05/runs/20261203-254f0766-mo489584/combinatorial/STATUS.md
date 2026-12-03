# Combinatorial exploration of mo-489584

This is exploratory mathematics. No full theorem and no Lean certificate has been produced.

## Exact finite search

`search.py` processes possible denominations in ascending order. Each branch stores the unique optimal multiset for every already decided total. At total n, it tests all choices of a final coin, deduplicates the resulting sorted multisets, and permits skipping denomination n exactly when the optimum is unique and the growth deadline has not expired. Choosing n makes its optimum the singleton.

Two already proved consequences of unbounded gaps prune denomination choices: a positive difference has at most two occurrences, and d,2d,x,x+d cannot all be coins when x>=2d. Both are in upstream R1/R2. The script does not serve as a checker receipt.

Run: `python search.py --k 8 --budget 1000000 > k8.jsonl`.

All 255 possible first deviations A=256+r, 1<=r<256, were excluded. Each search has both an exhausted stack and an empty survivors list. Total nodes: 100808. Largest tested total before contradiction: 832=13*256/4, at r=160=5*256/8. For B=32 the corresponding hardest case r=20 ends at104 with201 nodes.

## Structural directions

1. The at-most-two occurrence lemma implies **gaps tend to infinity**, not only unboundedness: for every fixed D there are finitely many coin pairs with positive difference <=D. This alone does not solve the problem.
2. Under growth bound a_next<=2*a and initial coin1, every positive integer has a distinct-subset representation. Indeed each next denomination is at most one plus the sum of preceding denominations, inductively. Unique shortest representations need not be immediately squarefree in a partial system: prefix1,2,4,8,13 still has unique shortest representation16=8+8.
3. A proposed general bridge is UniqueSSR plus unbounded gaps implies dissociation (distinct finite subsets have distinct sums). This would solve the root using growth and counting, but it is presently unproved. Small mixed-radix examples with unique shortest representations do not yet refute it.
4. The scaling pattern is suggestive, not established: the hardest observed deviation is A=13B/8 and extinction at13B/4. Odd deviations frequently force small forbidden differences; even deviations can persist through scaled versions of smaller obstructions. Optional odd correcting coins prevent assuming parity descent without a proof.

Only files under this combinatorial directory were written. Root owns the fleet claim and final integration.
