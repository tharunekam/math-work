# FactorDB and Brent table checks

The two fixed-layer cofactors (13313^64+1)/2 and (39937^64+1)/2 and the 917-digit C were looked up directly on FactorDB on 2026-12-08. Each independent JSON response records status C and one listed entry equal to the entire input. The entries multiplied back exactly in all three cases.

The gzipped Brent table downloaded directly from its ANU host has SHA-256 1adcc3d76c8fdb54c7ce49fda4e6ef7759b7599de08146538e8885712a8bc00d. All 385,251 rows have the three fields base, exponent/sign and decimal factor. Taking the product of all 385,251 listed factors modulo each of the three cofactors gives an aggregate gcd of 1 in each case. The archive does list the already-known factor 1238926361552897 of 2^256+1. These reads provide no additional divisor of the three target numbers; none of the support bounds relies on this database query.
