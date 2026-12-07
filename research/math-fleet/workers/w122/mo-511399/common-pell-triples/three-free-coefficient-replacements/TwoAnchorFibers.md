# Two prescribed inputs and 412 complete fixed fibers

We searched for additional positive inputs on integer triples 0<a<b<c by retaining two inputs from a known five-input model. A fixed coefficient triple has a complete positive fiber once every positive integer x with (1+ax)(1+bx)(1+cx) square has been found. The 412 selected triples below have 1,287 such inputs in total.

| Selection | Exactly three | Exactly four | Exactly five | Triples |
|---|---:|---:|---:|---:|
| First search | 328 | 31 | 8 | 367 |
| Additional triples from five coefficient searches | 42 | 2 | 1 | 45 |
| Union | 370 | 33 | 9 | 412 |

The first search takes each distinct pair of positive inputs below 20,000,000 from the twelve five-input models in verify.mjs. There are 104 eligible pairs. For each pair the exact square-class join in that file finds all positive triples a<b<c≤250,000 giving square products at both inputs. The 16,764 incidences represent 16,681 distinct coefficient triples. Testing each complete triple through x=100,000 and retaining the two prescribed inputs, even when they exceed this bound, gives 367 triples with at least three observed inputs. two-anchor-primary-pool.json records every joined triple and its prescribed inputs. two-anchor-primary-selection.json records the retained triples and observed inputs in solver order.

The additional searches use the five input pairs (1,6), (1,7), (2,11), (3,15), (4,8), each with c≤1,000,000. The corresponding coefficient joins gave 1,834, 2,569, 633, 647, and 417 triples. Scanning through x=200,000 retained 103 distinct triples with at least three observed inputs. Forty-five were outside the 367 primary selections. The two initial height cutoffs govern selection. The subsequent fixed-fiber proofs include all positive integral heights on each selected triple.

The elliptic-integral-point calculation calls the existing genericCover in sadowski-special-fibers/verify_generic_norm_cover.mjs on each of the 412 distinct triples. The resulting 3,090 square classes yield exactly the inputs and positive ordinates in two-anchor-complete-fibers.json. The independent fixed-fiber replay returns the following additional fourth inputs beyond the primary 100,000 scan.

| Coefficients | Additional input |
|---|---:|
| (2,6,38828) | 2,270,580 |
| (57,173,39674) | 119,713 |
| (1,9,124) | 157,921 |
| (1,21,703) | 103,040 |

Large fifth-input controls include 45,010,680 and 564,932,600,111 on previously recorded five-input charts. A separate solve on (10,791,64081), sampled among primary triples with just two inputs in the initial selection scan, gives precisely (x,y)=(1,23628),(8,512649),(256320,2921640050879). The third input falls outside that scan. Its eight square classes and full receipt are included separately in the JSON file.

Run the following in this directory to repeat the joins, the scan, the complete fixed-fiber proofs and the positive ordinate checks.

```sh
node reconstruct-two-anchor-fibers.mjs results.json
```

The finite search bounds apply to the coefficient joins and the preliminary scans. The 412 individual conclusions and the separate (10,791,64081) conclusion apply at all positive heights. The previously recorded five-input curves serve as positive controls. The selected models include nonprimitive triples.
