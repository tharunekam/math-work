# Weighted K4 host obstruction: all 182 orbit/profile cases checked

This strengthens ROOT-HOST-MISSING-PAIR-BUDGET.md under the same conditional support-31, fourteen-residue rank-seven assumptions. No complete MO 460505 witness or unrestricted obstruction is claimed.

For a fixed K4-generated host U with short quadrangle Q, the other positive directions of weight three must lie among Y, obtained from the 897 eligible points by removing all secants of R union Q and all nonshort directions of U. Let x_p indicate membership in the seventeen weight-three directions. For every projective hyperplane h, let r(h) be the fixed residue weight. The exact identity W(h)=24+3A(h)<=75 implies

    max(0,ceil((24+3*1[U contained in h]-r(h))/3))
      <= sum_{p in Y intersect h} x_p
      <= floor((75-r(h))/3).

On each projective line through a fixed short r, at most one selected point distinct from r can occur; otherwise that line has three shorts. Include these rows, 0<=x<=1, and equality of each of the six score-class counts with its given profile (two opposite inequalities). Since a K4 host is contained in four free hyperplanes, the total score is at least 68. Exactly seven of the previously verified 118 profiles meet this bound.

The 154 candidate short quadrangles fall into 26 orbits under the eight checked weighted residue automorphisms. For each of the 182 orbit/profile combinations, the complete geometric system is necessary. For A x<=b, x>=0, an integer certificate y>=0 with A^T y>=0 and b^T y<0 excludes the case. Solver output is used only to find y; an independent standard-library verifier reconstructs every column, verifies all signs and strict gaps, and checks that the 182 cases are exactly partitioned.

## Complete result

151 orbit/profile pairs are excluded and 31 remain unresolved by these tests. Expanding the orbit sizes gives 900 excluded and 178 unresolved of the 1078 labeled pairs. Only 94 of the 154 candidate short quadrangles are compatible with any of the seven possible profiles. Thus 60 short quadrangles are excluded for a K4-generated host, improving the earlier unconditional covering exclusion of 32. The three profiles with no remaining K4 quadrangle are not excluded for other host types.

| score profile (0 through 5) | remaining labeled quadrangles |
|---|---:|
|0,0,0,3,11,3|4|
|0,0,1,1,11,4|16|
|0,0,1,1,12,3|86|
|0,0,1,2,10,4|0|
|0,0,2,0,11,4|72|
|0,1,0,0,13,3|0|
|0,1,0,1,11,4|0|

The independent exact replay exited zero:
    K4 DOMAIN 154 WEIGHTED ORBITS 26 SIMPLE CERTS 6 SIMPLE COLUMNS 4804 DISTINCT QUADRANGLES EXCLUDED 32
    PROFILE DOMAIN 182 CERTS 151 SURVIVORS 31 EXACT COLUMNS 120989 STRICT GAPS 5190 370841
    EXPANDED CERTS 900 EXPANDED SURVIVORS 178 QUADRANGLES WITH ANY SURVIVOR 94

## Sources and certificate inputs

The exact generator (Python 3.13.5, numpy 2.3.5, scipy 1.17.0) is rootcover-fast.py at c90a70aa0d4db882e394d5d5419ac27d33716dff. Source Git blob b7b90a90f9854eeaf3b21a2232b771713e555216. The independent standard-library verifier is verify-rootcover.py at 68ca8b2e5ed408c582d2473d6cc117cdfcf568db, blob f531d89fc2a13c24cb00b8dd353878b7c7d1cfa4. Both readback blobs match the executed local source bytes. The generator takes zero-based half-open orbit endpoints; the completed intervals are 0-6, 6-14, 14-24, 24-26. The initial direct-dual and faster slack solver agree on the classification of the first six orbits. The interrupted 14-26 run durably completed through orbit 23, and the final two orbits were separately completed. The exact independent replay used the union of those complete disjoint intervals.

The full local replay archive contains graph14-4.json, profiles-cert.json, rootcover-cert.json and rootcover-all-profiles.json, together with all sources, commands, output and SHA256SUMS. The exact combined certificate and simple certificate SHA256 values are respectively 8b357439f22ff12f9a58c3beb46779f38642066daf96945a875268983d2708a3 and a1a0d6e73b4bdecf529bcd3807d8d7631328b7b3bf7599b3441fee1820562478. Exact replay stdout SHA256 is 55400d1d140d2a4dae7e32ed5f6b24f2f0883c2769cb82f5eff219954aac2c57. The archive SHA256 is e56bf44634a188a64d4ce62bf5478fb5b58dd2ef7e04c1ea6f8b21989d82eb21. The large coefficient collection is not yet published to this repository; these hashes bind the locally archived inputs.

## Remaining orbit/profile frontier

Rows are [four normalized frame coordinates separated by slashes, orbit size, score profile]. These are all 31 remaining combinations, not constructions.

```json
[["00000111/00001011/00001101/00001110",2,[0,0,1,1,12,3]],["00000111/00001011/00001101/00001110",2,[0,0,2,0,11,4]],["00000111/00010011/00010101/00010110",8,[0,0,1,1,12,3]],["00000111/00010011/00010212/00010221",8,[0,0,1,1,12,3]],["00000111/00010011/00010212/00010221",8,[0,0,2,0,11,4]],["00000111/00100011/00100101/00100110",8,[0,0,2,0,11,4]],["00000111/00100101/00100122/00100221",8,[0,0,1,1,12,3]],["00000111/00100101/00100122/00100221",8,[0,0,2,0,11,4]],["00000111/01000011/01000101/01000110",8,[0,0,1,1,11,4]],["00000111/01000011/01000101/01000110",8,[0,0,1,1,12,3]],["00000111/01000011/01000101/01000110",8,[0,0,2,0,11,4]],["00010011/00100011/00110001/00110010",8,[0,0,1,1,12,3]],["00010101/00100101/00110001/00110100",2,[0,0,1,1,12,3]],["00010101/00100101/00110001/00110100",2,[0,0,2,0,11,4]],["00010101/10010001/10010202/10020201",8,[0,0,1,1,12,3]],["00010101/10010001/10010202/10020201",8,[0,0,2,0,11,4]],["00010110/00110010/00110220/00120210",8,[0,0,1,1,12,3]],["00010110/00110010/00110220/00120210",8,[0,0,2,0,11,4]],["00010110/01000110/01010010/01010100",4,[0,0,1,1,12,3]],["00010110/01000110/01020120/01020210",4,[0,0,1,1,12,3]],["00010110/01000110/01020120/01020210",4,[0,0,2,0,11,4]],["00011001/00011100/00012102/00012201",8,[0,0,1,1,12,3]],["00011001/00011100/00012102/00012201",8,[0,0,2,0,11,4]],["00011010/00101010/00110010/00111000",2,[0,0,1,1,12,3]],["00011010/00101010/00121020/00122010",4,[0,0,0,3,11,3]],["00011010/00101010/00121020/00122010",4,[0,0,1,1,11,4]],["00011010/00101010/00121020/00122010",4,[0,0,1,1,12,3]],["00011010/00101010/00121020/00122010",4,[0,0,2,0,11,4]],["00011100/10001100/10021200/10022100",4,[0,0,1,1,11,4]],["00011100/10001100/10021200/10022100",4,[0,0,1,1,12,3]],["00011100/10001100/10021200/10022100",4,[0,0,2,0,11,4]]]
```

An independent exploratory split host-incidence relaxation with 10474 columns and 121 rows left every one of the 118 profiles numerically feasible. No additional general histogram-rank exclusion follows. No construction reservation or other worker assignment was modified. The unrestricted root remains open.
