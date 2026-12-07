# The path-distance permanent at order 54

Let Dᵢⱼ=|i−j| on 54 sites. For every nonidentity permutation f of the distances 1 through 53, extended by f(0)=0, the comparison gives per(f(D))>per(D). The recorded inequalities use the previously established exp(q/256) margin, where L=Σ_d(f(d)−d)² and q=L/54². The normalized natural permanent has the certified upper endpoint 1.193098598922.

| Exact displacement energy | Certificate |
| --- | --- |
| 2 through 48 | The local cofactor comparison proves all 24 even energies. Its least slope margin is 35,830 millionths. |
| 50 through 58 | A joint capacity and local-slope price on the assignment graph certifies all five energies. The least slope margin is 27,090 millionths. |
| 60, 64, 66, 68, 70, 72 | A local failure restricts both raw variance and the local slope. Conditioning the direct comparison on these two inequalities certifies the full remaining raw interval. |
| 62 | Every direct failure lies at or below raw ratio .450000. A separate local partition forces the same permutation to have ratio at least .454321. |
| 74 through 138 | The direct stochastic-moment and reflected-block bounds, using the new primitive prices, cover the whole raw-variance domain at every even energy. Their least normalized lower bound is 1.1933828. |
| 140 through 156 | The earlier direct and reflected-block comparison covers the whole raw-variance domain at each of the nine even energies with newly calibrated order-54 inputs. |
| 158 and above | The reflected shelves cover .054≤q≤.126, and the capacity ladder covers q≥.126. The first lattice energy in this range is 158. |

Since L=Σ(f(d)−d)²≡Σ(f(d)−d)=0 modulo 2, the rows cover every nonidentity permutation. All finite raw intervals were checked up to their certified maximum .606516, including endpoints. At L=62 the first local partition, its conditional direct test and the denser local partition apply to the same permutation. If both local tests fail, its raw ratio is at least .454321 and belongs to a region on which the conditional direct test succeeds. The separation between .450000 and .454321 is strict.

The primitive-gram-assignment manuscript proves the integer assignment bound on the raw row-sum penalty and the capacity correction. It uses a mask already present in the exact-energy graph, and can price the row-sum loss jointly with a raw-variance interval and a local slope restriction. The order-specific code regenerates the trial scale, cofactor inputs, spectral moments, elementary symmetric bounds, raw assignment coefficients, static comparison, and all matrix and graph bounds. The strict permutation comparison here is a finite-order result for the original unrestricted band relabeling problem.

On a W853 checkout containing the earlier finite-energy-55-57 directory, run `node finite-energy-54/cutoff-54.js` from `research-notes/asymptotic`. The entry point creates a fresh temporary directory and recomputes every output. For the recorded first calculation, unpack `order-54-first-data.tar.gz` and run `python3 verify-54-first.py first-54-data`. It reproduces the first receipt and checks the closed intervals, the separate variance calculation at energy 62, and the two continuous shelves. The archive includes the full raw and local tables, conditional integer prices and all constituent first receipts.
