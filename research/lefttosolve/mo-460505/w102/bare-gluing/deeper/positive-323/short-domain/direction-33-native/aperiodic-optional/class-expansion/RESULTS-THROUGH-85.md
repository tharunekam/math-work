# Signed and physical consequences of the two primary D33 planes

Assume bare specimen 323 and the signed assignment `D(1297)=33`. The two compulsory primary vector-plane tables have template IDs 1660 and 1664. Both must be considered in the disjunction. An exclusion below applies to the conditional specimen; no step asserts a solution of MO-460505.

## Incidence classes

The independent aperiodic P1 tests provided 55 and 39 new exterior assertions in the respective primary models. The corresponding assertions belong to 13 and nine distinct ambient membership classes. Every assertion in the same class has equal truth value. Propagating across all 7,612,947 assertions yields 623 new exteriors on 72 compulsory fragments for 1660, and 616 on 75 for 1664. None supplies a further marked P1 exterior beyond those original seed sets. Comparing these two results with each original primary ledger gives 561 common exteriors on 71 fragments, of which 45 are the seed comparison’s previously reported marked-plane points. The two model ledgers and their intersection can be replayed from the original bare data.

Each pair of known members in a compulsory fragment has a physically determined third if its signed direction is specified. A newly excluded third rules out this signed family. This proves 159 and 193 further single-family exclusions in the individual primaries. Matching these constraints against all 36 compulsory native domains removed an additional 15 and 19 rows. The common result is 173 new long signed orbits and 519 cells. Of these, 168 have signed-pair evidence in both primaries, two have one signed-pair and one absent mandatory native host, and three have absent mandatory native hosts in both. The 1,468,557-cell conditional bitmap has SHA256 `8484d119c5dc9c8af78ec243fe2a2e175a32ced31032d763bc489e00832ba674`. The reconstruction is `verify-signed.mjs`.

## Original two-host alternatives

Original support-19 alternatives are indexed in `../../primary-K-native-35.json`, where K is the primary template. Three indices 83, 86, 87 under 1664 prescribe the forbidden short 1415. Their signed native row IDs are 1252, 2835 and 2836. This crosswalk updates the preceding count of 81 original two-host contradictions to 84. It involves existing physical evidence, including the earlier reduced proof from original case 75.

For each remaining locally reserved alternative, the known native and signed host lines imply closure of every compulsory geometric fragment. Each new membership also applies to every equal incidence in the same primary class. For primary 1660 the 109-row pass omitted the independently active deeper computation at original index 34. It ruled out original case 142 by a 23-step trace terminating with 28 distinct members in the same 27-point fragment. The only signed information the trace uses from that secondary table is the one long orbit with axes 112, 1374, 1396 and sum 1265. The other 108 tested alternatives force a combined total of 31,404 branch-specific additional positive memberships. The disjoint 36 low-index primary-1664 alternatives yield 10,894 further branch-specific positives. These counts sum the grades across alternative models. Individual surviving alternatives remain eligible for stronger tests.

The new exact count is 85 excluded original two-host alternatives out of 291. Primary 1660 retains 109 original alternatives and primary 1664 retains 97. The earlier 64-case hosted range includes three entries already superseded by the short-1415 certificate. The singleton certificate changes the 1660 native table count from 21,196 to 21,195. The 1664 count remains 22,372 and the common signed bitmap SHA256 is unchanged.

## Cold replay

From the repository root, set a scratch directory for the reconstructed equality labels and put the repository-relative short-domain path into `SD`.

```sh
SD=research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain
NODEDIR="$SD/direction-33-native/aperiodic-optional/class-expansion"
INPUTS="$(mktemp -d)"
node "$SD/reconstruct-1996-incidence-input.mjs" "$INPUTS"
node "$NODEDIR/verify-signed.mjs" "$INPUTS"
node "$NODEDIR/fixed-signed-horn.mjs" "$INPUTS" 1660
node "$NODEDIR/fixed-signed-horn.mjs" "$INPUTS" 1664
```
