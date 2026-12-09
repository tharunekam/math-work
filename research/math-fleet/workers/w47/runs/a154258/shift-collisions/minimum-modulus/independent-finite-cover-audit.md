# Independent exact finite-cover audit and removable sample shifts

The existing mixed-parity lower-bound certificate excludes a covering of 255 duplicated Fibonacci shifts by nine distinct odd prime factors. This review uses the pinned data from 497ae2e6bacc736be4c2b203d489e6b021a03ee3, not the original profile generator or its search implementation.

## Independent reconstruction and replay

* Explicit direct enumeration of 64,961 admissible pairs in the box 2 <= s <= 384, 2 <= t <= 192 recovers two distinct admissible index pairs for all 255 shifts (127 even and 128 odd). The exact pairs are recorded in independent-sample-witnesses.json.
* Generate all primes below 3,000 by a sieve. For each of the 32,385 unordered differences, repeatedly divide by its gcd with the full primorial of the 430 primes, rather than trial-dividing separately. The result preserves divisibility by every prime at least 3,000. At each anchor compute all subset gcds of its stripped differences, including the empty gcd zero. Any actual prime class of at least three positions is represented exactly: the gcd of the differences to all its members is divisible by the prime and divides every member difference, whereas divisibility by that gcd implies membership in the prime class. The resulting 3,742 small-prime masks and 1,406 large-prime masks exactly match the original 5,148 profiles, with no missing or extra mask.
* The independent 16-bit table-popcount traversal verifies all 2,148 inclusion/exclusion branches and all 2,149 capacity leaves, with 10,965,005 actual capacity inequalities. Every leaf has positive integer slack; 72 have slack exactly one. All 4,297 nodes are reachable once.

## New smaller sample certificates

There are 21 individually removable positions, listed below by zero-based sample index. For each such index **the remaining 254 sample shifts still admit no nine-choice cover**, using the same branching tree and reweighted capacity bounds. This does not claim that all 21 can be removed simultaneously.

At a leaf with at least two units of slack, deleting one sample point preserves the strict capacity deficit without changing its weights. At a tight leaf let C_l be the maximum number of uncovered points in an available mask of label l, padded to two for the arbitrary-pair relaxation. The sum of the k largest such capacities (padding with 2 where necessary) is an upper bound on k choices. After deleting one point j the maximum for a label drops by one if and only if j occurs in every maximizing mask and the old maximum exceeds two; otherwise the padded maximum is unchanged. Thus exact per-label intersections of maximizing masks recompute the post-deletion top-k sum without solving a new search. The 3,053 relevant tight-leaf/deletion combinations were checked exactly. All 21 listed deletions preserve a strict deficit at every leaf; the other 234 are not certified by this particular reweighting. They are not asserted to admit a cover.

- 16: 82946 (pairs (23,13) and (25,11))
- 49: 3639370033750611 (pairs (75,38) and (76,36))
- 50: 9527994445996953 (pairs (77,39) and (78,37))
- 54: 170972923095931113 (pairs (83,42) and (84,40))
- 55: 447612923821069554 (pairs (85,43) and (86,41))
- 77: 2180254067154993275622003 (pairs (117,59) and (118,57))
- 81: 39123071813910765390945843 (pairs (123,62) and (124,60))
- 103: 498899094063075010443631924944978 (pairs (157,79) and (158,77))
- 107: 8952380999520064997042855116039398 (pairs (163,82) and (164,80))
- 125: 2430061155619744299862580109337477527939 (pairs (189,95) and (190,93))
- 130: 114161147458262146170046778043720636687753 (pairs (197,99) and (198,97))
- 141: 251953600713528690761369744655396304362744627 (pairs (213,107) and (214,105))
- 157: 26123053226750020559900593565498219519600610847203 (pairs (237,119) and (238,117))
- 161: 468759170220183279437358961873407966956636512560483 (pairs (243,122) and (244,120))
- 176: 11907676101912144932292421250262143462544441652199629826 (pairs (263,133) and (265,131))
- 189: 280821702083286464429119752255835214103187425063098566118979 (pairs (285,143) and (286,141))
- 193: 5039140980411269552889347446927200964717976447914377525829443 (pairs (291,146) and (292,144))
- 210: 1367839545127211971838549676710368950263527790898654383709390981753 (pairs (317,159) and (318,157))
- 214: 24544884727012256516606139985849038232057675079674389135619885329993 (pairs (323,162) and (324,160))
- 237: 312997425468901631846211296526675939898581821416272704116561508604252075603 (pairs (357,179) and (358,177))
- 241: 5616510909743666832961148780163395210045766223438990455874841302909961323923 (pairs (363,182) and (364,180))

For an odd modulus M with at most nine distinct prime factors, every shift blocked by gcd(a-d,M)>1 belongs to a residue class for one of those primes. Small primes have their own labels. For a larger prime its class of at least three points appears in the complete gcd profile census, with each mask given a synthetic label; identical masks need not be used twice. Classes of at most two points are included in the arbitrary-pair allowance. If all remaining shifts were blocked, these classes would give a forbidden nine-choice cover. Hence for every one of these 21 deletions there is an unblocked duplicated shift d among the remaining 254. By Dirichlet, there are infinitely many primes p congruent to a-d modulo M, with n=p+d on the progression and two distinct admissible pairs for that prime. Since M is odd, sufficiently large odd primes in the progression give the desired duplicated prime witnesses without any parity restriction on the progression as a whole.

The original exact ten-factor upper bound is unchanged. This new lower-bound certificate is an exact arithmetic and written mathematical result, not a new Lean kernel acceptance, not a proof of simultaneous prime occurrences, and not a proof of the unrestricted Sun conjecture.

## Immutable evidence

- Complete independent capacity audit: bdc6c849c131037ac49297c46b90be2b4d670f03
- Complete independent profile reconstruction: 3b5b67390b3f8a5b2adb7dcda023e70a8d79869f
- Single-deletion certificate: b42602f0fa44f370f8873d81e08b9737ad4418e7
- Explicit sample witness extraction: d298cd36c6d6336d7d55ae4138a6d628fc223bdd
- Existing native formal verification run: 48258772670 (no terminal verdict at inspection).
