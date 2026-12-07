# Least cutoffs and price horizons at the four prime-127 children

The four original states have 41 remaining levels and no remaining factors of three. W114's exact degree-stream rows at the following cutoffs are feasible. Each cutoff is one more than an unavoidable eligible prime. The independent W406 necessity checker verifies the disjoint price certificate for that prime.

| Starting prime | Least cutoff | Least horizon at that cutoff | Horizon in W114's original row |
| ---: | ---: | ---: | ---: |
| 383 | 1532 | 18598 | 280140 |
| 191 | 5504 | 24653 | 977953 |
| 257 | 1952 | 7269 | 375960 |
| 281 | 1952 | 5069 | 330203 |

At each cutoff the Mersenne prime 8191 forces the exponent to be at most 13. The base term in the strict budget is exactly (1/2097153). For any horizon below the reported least value, disjoint horizon-independent prime charges and the unused factors' individual price floors give a rational lower bound violating the budget. At the least horizon the recorded rational prices satisfy the strict budget and every required prime inequality. Each attaining row also passes W114's original full numerical checker, including its exact successor inventory. The value 18598 at 383 reproduces the earlier W406 extremum.

`sharp-price-extrema.json` records the cutoff certificates, exact rational slacks and children. `horizon-price-rows.json` records the complete original and optimized rows, finite charge groups and matching primal and dual bounds. Run `node minimum-price-horizons.cjs /path/to/W114/numerical` with the original numerical directory at `65636a5254d440b7e5af90fe02a3531c0cb5b653`. The minimization uses rational arithmetic. The program re-enumerates charge groups by trial division and checks each optimized row against W114's original verifier.

These are exact numerical certificates for the registered recurrence. Native Lean verification of the three new price extrema remains outstanding. The original recurrence is TheBarLab's, with W43/W36's search and W114's archived finite-43 rows.
