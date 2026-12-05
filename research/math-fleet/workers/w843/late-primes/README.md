# Exact tail capacity with rows of size at most two

Let S be a finite set of sites and F a finite set of positive moduli. For each modulus p, one may choose one residue a(p). A chosen residue covers those sites congruent to it. Suppose no residue of any p in F contains three sites of S. Draw an edge of color p between any distinct elements of S congruent modulo p. Let ν be the largest size of a matching whose edges have distinct colors.

The maximum number of sites covered by a single simultaneous assignment is min(|S|, |F| + ν).

For the upper bound, fix any assignment and give each covered site to one chosen modulus that covers it. Each occupied modulus owns either one or two sites. Each modulus owning two sites defines a matching edge, the owned pairs are disjoint, and their colors are distinct. If there are d pairs and q occupied moduli, exactly q + d sites were covered. We have q ≤ |F| and d ≤ ν.

For the lower bound, choose a largest such matching. Set each of its ν residues to the common residue of the paired endpoints. From the |S| − 2ν remaining sites and |F| − ν unused moduli, match min(|S| − 2ν, |F| − ν) sites injectively to moduli and choose the corresponding residues. Other unused residues may be arbitrary. The construction covers at least 2ν + min(|S| − 2ν, |F| − ν) sites, equal to the stated upper bound. This includes the cases of empty S or F.

Fixing the modulus 2 leaves sites in one parity class. For odd p, distinct surviving sites in one p-row differ by a positive multiple of 2p. Three such sites span at least 4p. Thus the row hypothesis holds whenever the diameter of S is smaller than 4p for each late modulus. This argument applies whether or not the moduli are prime.

At cutoff 61, use the explicit witness residues through 31. Between 1 and 131 this leaves 11 sites. Extending the interval to 132 leaves 12 sites. The seven remaining primes are 37, 41, 43, 47, 53, 59 and 61. In both cases the maximum matching has size 4. It uses (40,114) modulo 37, (42,124) modulo 41, (34,120) modulo 43 and (24,118) modulo 47. The exact coverage maximum is 11 in both intervals. This rules out extending this fixed prefix. The independent full certificate handles every prefix.

For S = {0,2,10,14} and F = {5,7}, each prime can individually cover two sites. The two possible pairs share 0, so ν = 1 and the exact maximum is 3. Summing the separate prime capacities gives 4.

Run `python3 -I matching.py` from this directory to regenerate checks.json. Its matching algorithm processes the primes in order with the set of used endpoints as the memoization state. A separate direct enumeration over every residue assignment confirms the entire maximum, including partial coverage, on 1,154 profiles across three nonempty prime families and the empty family.
