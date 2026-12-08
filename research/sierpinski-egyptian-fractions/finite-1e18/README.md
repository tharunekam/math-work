# Finite Sierpiński certificates through 10^18

The Lean source asserts a decomposition of 5/n into three positive unit fractions for every integer 2 ≤ n ≤ 10^18. It also constructs strict ordered denominators and bounded weighted divisors for each sufficiently large input in the registered progression satisfying the 25 residue masks.

The numerical replay uses two complete Chinese-remainder enumerations with different wheels. Their ordered lists coincide on every decimal interval. The masks retain 1,373,361 inputs including the unit. Of the nonunit inputs, 1,371,652 reuse a previous family and 1,708 use 825 additional families. The program checks the original positive fraction identity and both divisor witnesses separately for each input.

The checker verifies 120 disjoint prefix blocks in 24 independent modules. The root theorem and ordered-divisor theorem are then audited in the pinned Lean environment. [Kernel run](https://github.com/tharunekam/math-work/actions/runs/48093777232).

Reproduce the computational checks with Node.js. Use the registered R2 source at Git blob 2150a04f5e8de94335121fa6b1e97b2f2e2515d3 and the prior finite weighted-divisor source at 9c78093bf412e4fa2a8687225d213d55b94c8525. For i from 0 to 9 run `node extend.mjs registered-R2.lean prior-weighted-leaf.lean i shard-i.json`, replacing both occurrences of i with the index. The self-contained `RangeEighteen.lean` imports the registered R2 module. To reproduce the parallel kernel build use `node emit.mjs split RangeEighteen.lean SierpinskiCompute18` and the pinned build recipe in the linked native run.
