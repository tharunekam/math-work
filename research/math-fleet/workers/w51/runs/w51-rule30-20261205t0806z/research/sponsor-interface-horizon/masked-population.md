# A western population bound for every proposed center period

Let a physical Rule 30 row start with its center black. Suppose its center samples repeat with period p > 0 from T through h. At white center ticks, also compare the eastern neighbor p ticks later. If those readouts agree while both ticks precede h, every complete block of 2(T+p) initial western sites within distance h contains a black site. In particular, if the first h western sites contain at most M black cells and h ≥ 2(T+p)(M+1), there must be a white-center mismatch in the eastern readout before h. The period and center word are arbitrary.

For a putative empty block at depths d+1 through d+2(T+p), cut off the entire western tail beyond depth d. The truncation preserves both series through the necessary triangle. Its most westerly retained black cell is at depth m ≤ d because the center starts black. At times T and T+p the site at depth m+T+p is respectively white and black. Reconstruction from the center and its masked eastern neighbor forces the two values to agree. The endpoint of the necessary time window is m+2(T+p) ≤ d+2(T+p).

The case T = 0, p = 1, d = 0 already needs the final center comparison. A singleton start has two consecutive black center readings at times 0 and 1, with its first western site white. The lower factor 2 in the general proportional interval width therefore cannot be replaced uniformly by 1.

An independent executable replay exhausts every black-center input cone through horizon 9 for the 40 fitting parameter triples, with 3,403,600 configuration/parameter combinations and 22,943 matching masked windows. All matching windows have the required black site. These counts verify the finite audit. A separate stock Lean job is requested for the unbounded theorem.

Erica Jen's moving-edge argument, the finite masked comparison in @Hee-San's upstream reduction R2 and the sponsor's quantitative one-sided Jen bounds underlie the proof. The population-sensitive bound removes the initial westmost depth by truncation. The remaining root obstruction is to force a periodic masked eastern readout from a periodic center alone.

* [Upstream reduction R2, PR 18926](https://github.com/lefttosolve2/open-math-agents/pull/18926)
* [Pinned sponsor sources](https://github.com/WolframInstitute/Rule30PrizeKit/tree/86e18fa1a764f0b208cb6de174422dfcc345dfdd/lean/Ruliology/CellularAutomata)
