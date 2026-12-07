# Unrestricted B₃ deadline frontiers

Fix a strictly increasing finite B₃ row. A suffix consists of any fixed number of larger integer sites for which the enlarged row remains B₃. Order suffixes coordinatewise. Its Pareto frontier contains all suffixes for which no distinct legal suffix is coordinatewise smaller. An arbitrary vector of individual upper bounds admits a legal suffix exactly when it dominates some frontier member. Every suffix dominates a minimal one, since its lower orthant is finite.

## Successive frontiers

For any minimal suffix v of length k, let g(v) be the least legal next site. Such a site always exists. For instance, a site larger than three times the current maximum separates the triple sums according to their multiplicity of the new site. The point (v,g(v)) is minimal in length k+1. Any competing smaller vector must have its first k sites equal to v by minimality, and its last site must be at least g(v). This is the only minimal k+1 vector extending v. Consequently the frontiers are nondecreasing in cardinality, and the only infinite row all of whose successive prefixes are Pareto-minimal from the original base is its ordinary greedy continuation.

If the full old frontier is F, every minimal k+1 vector ends at or below max{g(v):v∈F}. Indeed its first k sites dominate some v. If its final site exceeds g(v), the actual extension (v,g(v)) dominates it strictly. This finite cutoff applies to every coordinate of every new minimal suffix. It uses the full previous frontier and does not impose a deadline hypothesis on the sequences being classified.

## Global normalized rows

With initial row [0], the signed-mask producer and an independent positive-mask orthant checker give the following exact counts. A deadline on the initial zero is automatic. Each recorded row is increasing and its three-element multisets with repetitions were checked directly for distinct sums.

| Rank, including the zero | Minimal rows | Least possible final site | Greatest final site among minimal rows | Minimum cubic price |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 1 | 1 | 1 | 1/8 |
| 3 | 1 | 4 | 4 | 4/27 |
| 4 | 3 | 11 | 13 | 3/16 |
| 5 | 9 | 23 | 32 | 15/64 |
| 6 | 30 | 45 | 71 | 33/125 |
| 7 | 267 | 82 | 138 | 104/343 |

At rank four the suffixes after zero are (1,4,13), (1,5,12), and (1,7,11). All 267 rank-seven faces and the independent verification data are in global-normalized-unrestricted-pareto-through-seven.json. No constraint on the sizes of the integer deadlines is needed for these finite classifications.

## The two cubic twenty-site rows

The row ending in 7722 has 1, 2, 9 and 32 minimal suffixes of lengths 1, 2, 3 and 4. The other row, ending in 7826, has 1, 3, 9 and 29. The two-site lists are respectively (11930,13950), (12169,13494), and (10760,15093), (11715,14727), (12210,13831). The first two pairs belong to the first row. The three remaining pairs belong to the second. The individual frontier files record the complete prefixes and full face lists.

## Independent replay

The producer unbounded_suffix_pareto.cjs uses the moving signed tables of moving_signed_deadline_search.js. At a partial suffix it constructs an actual greedy completion, then uses the upper orthants of recorded attainable rows to bound all still interesting next sites. The verifier verify_unbounded_suffix_pareto.cjs only reads the asserted face list and builds the positive one-, two- and three-sum masks. It checks all concrete triple sums directly, checks pairwise incomparability, and explores the complement of the asserted upper orthants. For an increasing vector p matched in its first j coordinates, every possible new site at least p_last−(k−1−j) is already in its orthant regardless of the later strictly increasing sites. If the prefix ceases to match any asserted face, verification fails. The recursive cap is therefore justified throughout, including for arbitrarily large integer suffixes.

The pure Lean sources SuffixPareto.lean, UnboundedSuffixCertificate.lean and GlobalParetoFrontier.lean implement the successor bound and an independent reflected orthant checker. GlobalParetoFive.lean and GlobalParetoSix.lean instantiate its arbitrary-deadline statements. UnitTwentyParetoPairs.lean supplies the two exact two-coordinate frontiers with a sparse certificate. The listed native results have completed independently. The new Lean declarations await a pinned kernel receipt.
