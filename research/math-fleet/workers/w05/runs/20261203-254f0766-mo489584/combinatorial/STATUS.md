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

The longest observed path for B=32 is `[1,2,4,8,16,32,52,72,91,96,101]`, with contradiction at104. For B=64,128,256 its nonbinary suffix scales by2,4,8. The small cases differ: B=8,A=13 ends by23, while B=16,A=26 ends by49. Consequently the B=32 maximal horizon104 exceeds twice the B=16 horizon98, and naive parity-only compression is invalid.

5. At the first defect A=B+r, the binary tie at A+r forces a correcting coin C in `(A,A+r]`. A strict inequality creates a smaller gap; equality creates a three-term arithmetic progression B,A,C. A further correction could force either a third repeated difference or a smaller gap. The obstruction to iterating this argument is that the two explicit tied representations need not remain globally minimal after earlier correcting coins appear. A proof would require a lower-envelope or active-pair invariant.

6. `uniform_gap.py` explores a separate conjectural bridge: a fixed nondissociated prefix T might force a nonunique optimum within a uniformly bounded distance of every terminal denomination M in a finite extension. Random valid completions of `[1,2,4,8,13]` at M=20,30,50,100,200,500 all became dense and had their first post-M tie at M+1. This is weak empirical support only. The raw experiments are in `uniform_gap.jsonl`.

## Strongest narrowed target from this exploration

Conjecture: if the first departure from binary denominations is A=B+r, with B a power of2 and 0<r<B, then UniqueSSR alone forces **every gap after A to be at most r**. No growth assumption is needed after A for this formulation.

`binary_gap.py` tests this claim by exact unique-prefix DFS. It imposes no growth, density or forbidden-difference conditions. It safely absorbs a branch once d,2d,x,x+d are present, with d<=r and x>=2d: the already proved pair-forcing argument then gives an infinite arithmetic progression with step d, ruling out all later gaps>r. Since d<=r<B, every absorbing d is in the original binary prefix and hence a power of2.

All branches were absorbed for all fifteen offsets at B=16, and for the selected scaled hardest cases B=8,32,64,128,256 with r=5B/8, plus B=256 with r171 and191. There were no unresolved horizon leaves and no pending states in those runs. The B256,r160 case used53261 nodes and explored through865. This is exact finite evidence for those parameter values, not a general proof. Counts, budgets and horizons are preserved in `experiment_receipts.json`.

## Two disproved shortcuts

1. **Monotone next-tie slack is false.** Let tau(F) be the first ambiguous shortest total for finiteF. For F={1,3,4,7}, tau=8, so tau-maxF=1. Adding8 gives F'={1,3,4,7,8}, whose first tie is11=8+3=7+4, so the slack rises to3. Both prefixes are nondissociated. `tie_slack.py` found this counterexample after94 tested extensions.

2. **A general linear bound C(T)=2sum(T) is false.** For any integer c>=2, let T={1,c,c+1}. It is nondissociated because1+c=c+1. Its first shortest tie is exactly c^2: c copies of c versus c-1 copies of c+1 plus one1. To prove earliestness, any two distinct representations of equal cardinality have count-difference vector a nonzero multiple of (1,-c,c-1), up to sign. One representation therefore contains at least c copies of c, giving total at least c^2. At c^2, c-1 coins have sum at most (c-1)(c+1)=c^2-1, so the displayed c-coin representations are shortest. For c>=7, c^2 exceeds maxT+2sumT=5c+5. This does not refute the binary-prefix r-bound because T violates the initial ratio<=2 condition.

## General bridge experiments

`general_prefix.py` studies the broader nondissociated prefix {1,c,c+1}, without any growth bound, imposing only exact prefix uniqueness and the existing two necessary consequences of unbounded gaps. The complete trees die for c3,4,5,6 at totals14,34,57,90 respectively. The c7 and c8 runs stopped at the explicit100000-node budget with52 and87 pending states; no conclusion is justified for them. Exact outputs are in `experiment_receipts.json`.

The theory agent `/root/prize_scout` separately found a paper proof of the finite theorem UniqueSSR(F) implies dissociation, using the maximum Apéry deficit. I did not duplicate that proof or claim it solves the infinite bridge. `/root/runtime_audit` is reviewing it independently.

## Handoff status

No full mo-489584 proof, counterexample, Lean source or Lean checker receipt was produced by this work stream. No fleet state, public note, branch or GitHub PR was mutated. Root owns the existing claim and any integration. Further brute expansion has stopped; the remaining task is a uniform symbolic argument, preferably the binary-prefix r-gap bound or a valid general fixed-prefix bound.

Only files under this combinatorial directory were written. Root owns the fleet claim and final integration.
