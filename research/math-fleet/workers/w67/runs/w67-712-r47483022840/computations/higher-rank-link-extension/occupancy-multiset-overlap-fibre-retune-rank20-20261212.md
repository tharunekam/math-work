# Rank 20 continuation of the exact full-partition fibre retuning

Same pinned inputs and exact directed replay as [rank 14](occupancy-multiset-overlap-fibre-retune-20261212.md). Filter prior.results to rank 20 and call replay with offsets [-18,-12,-6,0,6], enabling the selected-child shared-clock evaluator at every offset. Both previous q baselines reproduced exactly; all other construction data fixed. Ten exact evaluations, 5*(247318+354020)=3006690 overlap interval evaluations.

- d(25,20) >= 999454502005437694100401491355/10^30 at q=345, improving the previous q=327 value 999453955599470502141401651437/10^30 by 546405967191958999839918/10^30.
- d(26,20) >= 999849037064019315312745870739/10^30 at q=385, improving the previous q=361 value 999848794301777730355339568707/10^30 by 242762241584957406302032/10^30.

Best exact missing numerators and denominators and all ten downward rational outputs are in the adjacent receipt. These are catalogue improvements, not exact unrestricted densities, and the gap-six best is at the upper end of the tested grid. No global optimum or new Lean kernel credit for this optimization.
