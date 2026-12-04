# Four saturated positive cores, including two of combined rank nine

For each of the following cores the entries are roots, with both row pairs in ascending order. Let d and e be the cube-free parts of their respective positive horizontal and vertical cube gaps. All other horizontal pairs are rational points of E_d:Y²=X³−432d², after the common scale change, and similarly for vertical pairs on E_e. The ranks are exact.

| Source parameter | Core rows | d | e | Ranks | Distinct coefficient combinations tested |
|---|---|---:|---:|---|---:|
| 63 | (168,668), (385,705) | 36667 | 152551 | 4,4 | 43,007,364 |
| 63 | (1022,16878), (9779,17907) | 36667 | 100862431 | 4,5 | 387,223,668 |
| 29 | (2264,30281), (9062,30545) | 45353 | 91570681323 | 4,4 | 43,007,364 |
| 26 | (5829,173865), (76013,178577) | 1886852 | 54875406149551 | 5,4 | 387,223,668 |

All seven curves have PARI rank bounds equal to the indicated dimension. The exact rational generators and common scale for each core are in picard_selected_cores.json. picard_highrank_check.gp reruns the rank calculations. picard_highrank_sat.gp transforms each point list to PARI's minimal model and writes the input for eclib. Each list saturated with index change one, an empty incomplete-primes list and an exhaustive index bound at most 56. The torsion subgroup on each curve is trivial. All seven gaps are prime to 5 and 17. Reduction at these inert primes gives orders 6 and 18, confining rational torsion to order dividing 6. Every gap has a prime ≥5 of valuation nonzero modulo three. The 2- and 3-division polynomials then rule out all rational torsion as in picard_numerical.md. The point injection for rational torsion at such primes holds in odd good residue characteristic over Q.

Independently vary a third horizontal pair across the entire indicated horizontal basis box and a third vertical pair across its vertical basis box. All coefficient magnitudes are at most four in this calculation. Among noncontrol vectors on each axis, the old four roots, the two new row roots, and the two new column roots determine a unique missing cubed value. At every checked good prime the two relevant lower roots are recovered from their reduced elliptic points; pole or undefined cases survive conservatively. The four searches eliminate every one of 860,462,064 combinations via cubic residues at 43 primes per core. No positivity filter or mixed-trace restriction is required for these eliminations. Larger coefficient vectors remain possible.

Reproduce each case with python3 picard_highrank_cross.py CORE 4 4 using CORE equal to 0,2,5,16 in table order. The program verifies the rational curve equations, the two gap scale changes and the exact old-group vectors selected for omission. The saturation program is ../../elliptic/saturate_known. The rank, saturation and all four search outputs are included in this packet.
