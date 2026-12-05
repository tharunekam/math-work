# Signed native-host overlap for rooted specimen 323

The three audited tests exclude 54,354 of the 167,076 signed placements on 36 original native supports. All 36 retain candidates. Orbit 19 has the smallest remaining domain with 1,829 placements.

| Earlier unary, sparse and implication tests | Pass the fragment test | Fail the fragment test |
| --- | ---: | ---: |
| Pass | 116,888 | 10,372 |
| Fail | 16 | 39,800 |

The earlier exclusions number 39,816, and the fragment test excludes 50,172. Their union excludes 50,188. A further 4,166 of the 116,888 combined survivors prescribe one of the 120,375 forbidden signed defect cells. All three tests leave 112,722 placements. A placement specifies one native vector host. The complete incidence structure requires mutually compatible choices and further incidence verification.

All 16 earlier-only exclusions occur in orbit 2. Four signed variants occur for each of the four vertex pairs (362,131), (736,994), (736,1190) and (1457,131). All corresponding signed IDs are in the receipt.

## Geometric checks

The audit verifies all 3,481 fragments, each coplanar with affine dimension at least four, and enumerates their 46,335 triples. If a coset of a geometric vector host contains three distinct points of such a fragment, the coset and the fragment's plane are distinct. Their three common points must form a geometric line. Their coordinate sum specifies the signed defect on each difference. Deduplication leaves 109,873 requirements. Each canonical signed host is checked against these requirements, 129 known nonshort directions, and the two earlier forbidden signed line families.

In orbit 0, case 37 prescribes defect 15 on direction 113. A host coset contains 29, 284 and 414 of fragment 51. Their sum is 724, and the projective difference of 284 and 414 is 113. This contradiction excludes the host.

Case 143 of orbit 0 passes those tests but prescribes the orbit of sum 526 with projective differences 52, 255 and 271. Its proposed line on 187 and 726 has third point 216. Fragment 319 contains 187 and 726 and also the known line through 0 and 28 with third point 83. The vector plane of this known line contains 216 in its nine-point vector support. The fragment plane and the vector plane would then share four distinct points, forcing equality despite the fragment having affine dimension at least four.

## Reproduction

Use the W102 branch at `9056973c72fbf9316c03f9ea6751f177f00fee3b`. Let `P` be its `research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323` directory and `CANONICAL` the W102 `constructions` directory from `b64214ec2bc8459016e98b38bdd3a4be5cb333ce`.

```sh
J="$P/template-bank/joint-independent"
python3 "$P/short-domain/verify-nonvector-sums.py"
python3 "$J/crosswalk-fragment-hosts.py" \
  --canonical "$CANONICAL" --shortdomain "$P/short-domain" \
  --algebra "$P/point-sum-1446/independent-forced-host/audit-forced-hosts.py" \
  --historic "$J/local-implication-hosts.json" \
  --screen "$P/template-bank/nonvector-vector-hosts.json" \
  --output reproduced.json
cmp reproduced.json "$J/verified-native-overlap.json"
```

The audit checks a SHA-256 fingerprint covering all 36 originally reported tuple sets. The optional `--new-tuples` argument additionally checks every original JSONL tuple individually. The receipt SHA-256 is `3ecef92f21f12960d02044d674242d8b954076fb5d984c259d017f8165876936`. Each orbit has lossless signed-ID masks for the individual and combined tests.
