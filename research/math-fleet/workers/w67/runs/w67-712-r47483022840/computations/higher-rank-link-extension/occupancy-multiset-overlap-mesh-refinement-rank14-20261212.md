# Directed mesh refinement of full-partition bounds

At fixed fibre count and fixed probability/priority/repair data, the previous shared-clock interval association proof permits any finite partition of the integration interval. For each cell the lower survival estimate is integrated using the cell width; summing these certified lower estimates and taking the existing maxima/minima is valid on any mesh. Therefore finer meshes can be evaluated without changing the covering construction. No monotonicity of rounded estimates is assumed; compare each candidate against its prior certified rational bound.

Use the four pinned files in the receipt and parse the last JSON blocks of the first two. In the pinned JS replace `[-12,-18,-24].includes(off)` by `true`, repair grid uniform step 1/32 by 1/64 and dyadic depth 20 by 30, and bisect every selected-clock cell with integer midpoint after `grid.push(S);`. Filter prior.results to rank 14 and each gap separately; use offsets -5 and -1. All arithmetic BigInt; downward rounding independently checked.

- d(19,14) >= 997680192472581230931667247940/10^30 at q=246, gain 3945033777594532193/10^30, 110992 overlap evaluations.
- d(20,14) >= 999165554029858662892029911663/10^30 at q=277, gain 13655231284194480244/10^30, 162400 overlap evaluations.

No unrestricted exact density or new kernel credit.
