# Singleton first-wrap witnesses through half-size 2^36+4

The only positive circumference through **167,503,724,551** at which the one-black-cell ring center and the infinite one-black-cell center agree at their first wrap is **8**. At most **47** such circumferences lie in any interval of one trillion consecutive positive integers. Using the attributed dyadic records through rank 57 also gives an upper Banach density of **23/2^48**. The registered center-frequency question remains open.

The independent rank-37 forward and backward calculations gave 15 necessary residues of the half-size modulo 2^37. For ranks or small half-sizes below the finite gate range we use the full direct startup check in RANK-37.md. Our new 160-site positive-time front is computed by literal Rule 30 evolution. From each recorded front at time m we read the physical bit at site 2j+1 after j additional front ticks. A black bit with j<m excludes circumference 2m. The next necessary half-size with no known physical black witness is 83,751,862,276. Zero is outside the positive circumference range.

| Half-size | First failing j | Physical site 2j+1 |
|---:|---:|---:|
| 30,643,585,028 | 47 | 95 |
| 32,212,254,724 | 43 | 87 |
| 34,359,738,368 | 43 | 87 |
| 51,539,607,552 | 44 | 89 |
| 51,539,607,556 | 43 | 87 |
| 65,487,765,508 | 43 | 87 |
| 68,719,476,736 | 45 | 91 |
| 68,719,476,740 | 47 | 95 |

The final line uses four scalar physical updates from the full front at 2^36. The stored 160-bit state there is hexadecimal d06a1df4e725152d609000000000000000000001. Four literal updates give df6dbd2b9e60174ded9000000000000000000191. Another already tested rank-37 residue, 100,931,731,460, fails at j=43.

## Density and finite intervals

A black bit at site 87 or 89 repeats in the same half-size class modulo 2^38, since the first rank-38 difference is at site 90. We can therefore remove six distinct classes from the 30 lifts of the rank-37 list. Counting directly in this 24-residue periodic superset bounds every trillion positive circumferences by 47. Such an interval contains precisely 500,000,000,000 even circumferences. In one 2^38-period the superset has 24 points, and the remaining arc has at most 23. The direct small-ring computation covers the finite startup of the rank-37 screen; the exceptional small circumference 8 lies in this periodic superset.

After rank 38 there are two odd-record tests at sites 91 and 93 before rank 41, where site 100 first changes. Each of the 24 classes has at most two rank-41 lifts passing all those tests. At each of the distinct half-sizes 30,643,585,028 and 68,719,476,740 the sites 91 and 93 are both white, while site 95 is black. Each such point thus eliminates a further rank-41 lift from those allowed by the two record tests. This leaves at most 46 rank-41 half-size classes. Seven further published odd records at ranks 42, 46, 49, 53, 55, 56, 57 cut that proportion by 2^7. Converting half-size density to circumference density gives 46/2^49=23/2^48. As all the majorants are periodic, the comparison applies to upper Banach density.

The scalar checker uses all available positive-time witnesses. When an odd record is encountered, precisely one of the two children of each prior phase can pass. For an unknown decision the checker takes the larger permissible child count; for a known decision it takes its observed child. At an even record the child counts add. A known black bit whose site lies before the next record excludes its full cylinder. This tree calculation returns 47,104 of the 2^58 half-size phases as an upper count, agreeing with the elementary arithmetic above.

## Independent replay and source binding

A second computation with a separate four-tick direct-cone transfer traversed 34,359,738,368 physical updates at width 100. At **all 59** sampled times its complete physical front equals the low 100 bits of the 160-site calculation. The first failing index also agrees whenever it lies within the independent 100-site window. The subsequent 160-site continuation from 2^35 to 2^36 has its own immutable checkpoint. The independent 100-site calculation is still extending beyond 2^35.

| Data | Commit | Git blob |
|---|---|---|
| Rank-37 forward physical source-bound snapshot | eee4dd9fa86c34111b12a2a9e125bddeff5c8af8 | 8f0a6970460af8011eca913f739eb971ab361319 |
| First 160-site checkpoint at 2^35 | ce8be72ddbaabdd7550138795b9b0737b0ddcd1a | 0d277a2fd542dd2e27a220e5f7c92ce69d112171 |
| Second 160-site checkpoint at 2^36 | efe03badb49ac391e8d11fd23fa3e825c9e5d89d | c8afe74e0baa55873f97db6713ba5c1f83ea78cb |
| Independent 100-site checkpoint at 2^35 | a596212b05c334284abacc44f599d06dcb52d276 | 15e1ca37ee65f8349d1491983ab98641b9e68f94 |
| Independent four-tick cone source | f364c58421ef07bc7c143bcfa73c1eabc96679ae | 3b01d58d2c52f440d23f017f486b4f20576bb994 |

Each snapshot records its generating source. The three input snapshots needed for the short all-gate and 59-state consistency checks are included here. Run from their directory:

```
node phase-rejections.js rank37-forward-input.json positive160-2p36.json
node compare-positive-cones.js positive160-2p36.json cone100-2p35.json
```

The finite record positions through rank 57 are the same previously attributed source data as in RANK-37.md and AGREEMENT-PROGRESSIONS.md. The calculation supplies finite evidence and consequences of that explicit list. It makes no inference about an infinite continuation of the observed record pattern.
