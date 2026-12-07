# Two-site population from short temporal gaps

For any Rule 30 orbit, count black observations at a column and two sites to its east on the same finite time interval. Call these B and A. Let E_j count pairs of consecutive black observations at the first column whose time difference is ≤j. Only pairs entirely inside the interval enter. The count satisfies

    2B − min(3E_8, 4E_7) − 5 ≤ A ≤ 2B + 6E_17 + 12.

In particular on any sequence of observation intervals with B tending to infinity and E_17=o(B), A/B tends to two. The upper bound also gives a necessary local frequency of close pairs whenever A/B stays strictly above two. These conclusions apply to every full orbit, including the registered one-cell seed. The center frequency and its short-gap distribution remain unresolved.

Each potential reads the nine cells to the east as the binary number s, nearest cell first, and a clock h. Initialize h=g−1. At a white center observation advance the clock to min(h+1,g−1). At a black observation record the short-gap event h<g−1 and set h to zero. Thus a black observation one tick after the previous one sees clock zero, and the first black observation in a fresh interval is always uncharged. For both values of the free exterior bit e, the source script derives the next state s′ directly from Wolfram rule 30 on the nine consecutive triples.

For each triple (g,σ,P) the supplied array V verifies, on all transitions,

    σ (bit_1(s) − 2b) − P·1[b=1 and h<g−1] + V(h′,s′) ≤ V(h,s).

The arrays for (18,+1,6), (9,−1,3) and (8,−1,4) have initial maximal values 12, 5 and 5. Every entry is nonnegative, so adding the transition inequalities gives the result. The three arrays satisfy their Bellman equalities as well, on 36,864, 18,432 and 16,384 individual edges respectively. Run `python3 verify-gap-potentials.py` alongside the JSON to replay all 71,680 edge and 17,920 state checks. The full-orbit transfer for all three inequalities, the clock interpretation and all three finite sharpness witnesses also pass Lean 4.33.1. The generator and strict module receipts are in this package.

Trevor Cappallo and Claude's earlier sparse-pulse reduction, published in the Rule 30 Prize Kit, describes the first eastern column under globally separated pulses. It also gives an entry and latch mechanism. Here the observable is the second eastern column, with explicit finite error terms for arbitrarily frequent close pairs. [SparsePulseWall.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/46066f978db53af2857705061b9e08fad91203bb/lean/Ruliology/CellularAutomata/Rule30SparsePulseWall.lean)
