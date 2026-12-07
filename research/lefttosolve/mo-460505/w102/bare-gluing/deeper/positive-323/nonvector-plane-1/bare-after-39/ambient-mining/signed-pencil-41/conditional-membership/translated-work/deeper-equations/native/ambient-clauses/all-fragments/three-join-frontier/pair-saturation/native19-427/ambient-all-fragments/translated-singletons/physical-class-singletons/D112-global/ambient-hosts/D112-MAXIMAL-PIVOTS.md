# Maximal-pivot screen for the unbranched D112 orientation

The condition is specimen 323 and signed \(D_{112}=1637\), with the frozen joint domain of 118,926 possible vector hosts and all its surviving unsigned short quadrangles. Neither of the two complete native orientations is assumed. A point of short weight 12 has 37 hosts, and the other three shorts in these hosts give all 111 of its short neighbors. Thus every other short must occur with the pivot in at least one surviving *simultaneous* host quadrangle.

The [integer census](screen-maximal-short-pivots.cpp) records, for all 1,093 projective physical axes, its closed short-cohost neighborhood. It tests the five already prescribed shorts \(1,755,778,909,967\); the final four are in the compulsory vector host. It then discards quadrangles having a short outside that neighborhood and checks whether the remaining hosts can cover all 1,093 projective axes. Only existence of a local pattern is used. The screen does not assert those patterns can be chosen simultaneously across different hosts.

All 733 axes admitting any short host have at least 111 other prospective short neighbors. Exactly 372 of those axes miss at least one mandatory short in the cohost test; their possible weights are therefore at most 11. The other 361 also pass the elementary full-axis host-cover check. The sizes of their closed neighborhoods range from 551 to 690. [All 1,093 rows](D112-maximal-pivots.tsv) · [Exact 361 physical IDs](D112-maximal-pivot-receipt.json) · [Input digest and count replay](verify-maximal-short-pivots.py)

Rebuild from the same cap mask, signed table and compulsory-host file used for the frozen joint census:

```sh
g++ -O3 -std=c++17 screen-maximal-short-pivots.cpp -o pivot-census
./pivot-census prior-cap.bin D112-signed.txt domain.u16 cells.u16 D112-compulsory-host.txt --joint-hosts D112-maximal-pivots.tsv
python verify-maximal-short-pivots.py D112-maximal-pivots.tsv domain.u16 cells.u16 D112-signed.txt D112-compulsory-host.txt
```

The regenerated domain and signed carrier table have SHA-256 digests `1d691ddb670f3b013c3b93e325521356618cb10dbd1d65590210df6b94514055` and `e0222fa8611cdb94efc0d60aab66564ad9915cb428dced6ec0b853f94986cf2b`. Both native commands completed with exit status zero.
