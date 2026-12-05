# MO-314229 constructive search

Status is IN_PROGRESS. A full prefix packing would close the last open positive leaf `mo-314229.R1.H2`. The upstream R1.H1 proof already proves coverage from the finite area and separation conditions.

## Verified Lean

The generic `OblongCertificate.ofTables` theorem produces the exact upstream H2 once a complete packing table satisfies three finite checks. The same kernel run evaluated area, bounds, and pairwise separation on Recamán's 16-square. The sibling directory `../certificate/` contains the generator and receipt. [Kernel run](https://github.com/tharunekam/math-work/actions/runs/47490204753/job/145580960155)

The common-slope obstruction rules out any affine dissection of an oblong into two or more distinct oblong labels that have the same nonzero slope. The weighted strip identity and side bound apply to oblong tilings obtained from a squared rectangle by moving cuts. If the original rectangle has dimensions W by H and source square sides aᵢ, then the new widths and heights satisfy ∑aᵢ(wᵢ−hᵢ) = H·W′−W·H′. For a square target of side s this implies |H−W|s ≤ ∑aᵢ. The checker reported only propext, Classical.choice and Quot.sound. [Kernel run](https://github.com/tharunekam/math-work/actions/runs/47491351539/job/145584583374)

## Tested constructions

- Exact integer geometry recovered all four published prefix packings into an oblong. The prefixes ending at 3, 8, 20 and 34 fit in R4, R15, R55 and R119 respectively. Coordinates and source-image SHA-256 digests are in `prefix-dissection-data.json`. [Source](https://erich-friedman.github.io/packing/almost/)
- A 30-million-node fixed-inventory search examined 13 complements of verified square anchors. It exhausted the specific N=46 side-144 case and N=51 side-168 case. The other eleven remained open at that budget. Exact individual inventories and bounds are recorded in `residual-and-network-results.json`.
- The 34-piece Resta layout was paired with the complete published order-14 and order-16 rectangle network lists in 92,392 side/layout configurations. Four passed the interval screen. Exact integer SMT ruled out all four. The screen uses outward-rounded floating arithmetic. [Receipt](https://github.com/tharunekam/math-work/actions/runs/47489580464/job/145578996831)
- The 116,396-recipe mixed-integer model included virtual substitutions, guillotine dissections and five-block pinwheels. HiGHS found no feasible solution within 90 seconds for N=39–49 or N=50–60 in the last model. It reported infeasibility for the model on N=61–69 and N=70–78. [Receipt](https://github.com/tharunekam/math-work/actions/runs/47489090717/job/145577472897)
- Two independently tiled 1:2 halves supplied 1,178 new single-square inventories. The 3,880-inventory union had no complete cover for its tested prefixes through 92. [Receipt](https://github.com/tharunekam/math-work/actions/runs/47490020212/job/145580388437)
- Reserving up to 15 labels for an unknown final square visited 4,699,467 states across N=39–96. Of 44 admissible prefixes tested, 26 exhausted that restricted model and 18 reached their budget. [Receipt](https://github.com/tharunekam/math-work/actions/runs/47490456880)
- The squared-square network pair tests used the published orders 21–26. For the unequal side tuples at N=48, 50, 51 and 52, the per-board label intervals rejected all joint choices in the tested catalogue. For N=48 and sides 140/140, two pairs reached the support-union screen and neither passed interval matching. The N=51 sides 126/176 were reserved for the separate general skyline and CP-SAT solvers. [Receipt](https://github.com/tharunekam/math-work/actions/runs/47490844436)

## Running extensions

- The full published Moews rectangle list contains 12,679 source graphs of orders 9–16. Four shards have produced coordinate-checked inventories up through label 150. The combine step searches their union with the R121 and seed catalogue. [Run](https://github.com/tharunekam/math-work/actions/runs/47491211169)
- Eleven prescribed residuals of 22–25 tiles have a separate CP-SAT replay with exact line constraints and disjoint normal-pattern coordinate domains. [Run](https://github.com/tharunekam/math-work/actions/runs/47491537319)
- Both N=48 two-board paired-domino cases have prior exhaustive exclusions. Root desk note 934785 reports two programs exhausting all 5,419 unordered 70/70 area partitions. Note 1390072 rules out the 14/98 case in 1,206 nodes. The W101 replay is redundant and has been removed from further automatic runs. [Root desk](https://www.lefttosolve.com/p/mo-314229)

All precise negative conclusions above concern their indicated inventories or finite construction families. The unrestricted H2 existence question remains open.
