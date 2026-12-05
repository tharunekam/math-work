# Native host exclusions in specimen 323

The direct single-direction census and the two earlier sparse obstructions exclude 33,344 of 167,076 signed native host placements. They add 32,896 exclusions to the earlier 448 and leave 133,732 possible placements under these tests. Each of the 36 native Bose orbits still has placements available.

| Physical condition | Signed placements meeting the condition |
| --- | ---: |
| One of the 79 directions with an oversized triangle would have to be short | 32,968 |
| One of the 31 directions with a closed nine-point hull would have to be short | 0 |
| Direction 1446 would have to be short | 432 |
| At least one of the 111 excluded directions would have to be short | 33,328 |
| Directions 855 and 959 would both have to be short, beyond the preceding exclusions | 16 |

The 31 closed-nine directions are marked holes of the original long supports. None can be short in an admissible native host. Among the 432 placements requiring direction 1446 to be short, 72 also meet one of the new direct exclusions.

`short-host-census.json` gives all signed counts and lossless masks by orbit. Within an orbit, unsigned placements are sorted by the projective labels of the vertex pair `(v,a)`. Read the hex string as bytes. Bit `j % 8` of byte `floor(j/8)`, starting at the least significant bit, selects unsigned placement `j`. It represents four signed one-based case IDs, `4j+1` through `4j+4`. Use the mask `survives_all` for available placements and `new_over_historic_448` for the newly excluded ones.

## Reproduce the direct native-host result

Use the W102 `constructions` directory at `b64214ec2bc8459016e98b38bdd3a4be5cb333ce` for `CANONICAL`. Set `POSITIVE` to the W102 directory `bare-gluing/deeper/positive-323` on a revision containing the input receipts, and `JOINT=$POSITIVE/template-bank/joint-independent`.

```sh
node "$JOINT/verify-short-hosts.mjs" \
  "$CANONICAL/rigid-bose-screen.json" \
  "$POSITIVE/short-domain/direct-census.json" \
  "$POSITIVE/template-bank/case-1392-sparse.json" \
  "$POSITIVE/template-bank/case-1392-native-single-audit.json" \
  short-host-census.json
sha256sum short-host-census.json
```

The expected SHA-256 digest is `baa1dc01144a2d673572d1224cdc664d37a198213c11c70069443266651368a7`. The verifier reconstructs the signed difference table of the bare specimen, checks 2,161 individual mandatory joins and all 1,116 pairs in the closed-nine certificates, and replays the conditional proofs for the older rules. It rebuilds all 13-point projective supports of admissible native hosts and checks the exact IDs of all 448 earlier single-host exclusions.

## Reproduce the independent joint-only result

Among signed host pairs from distinct orbits, 1,804,408 compatible pairs satisfy a forbidden conjunction that requires both hosts. The program independently reconstructs 167,076 signed defect tables, finds the missing facts needed from a partner, and uses the original host insertion predicate in both orders. The saved receipt checks all 630 orbit pairs against the older universe, prior to the new unary exclusions.

```sh
python "$JOINT/verify_joint_only.py" \
  --canonical "$CANONICAL" --geometry "$POSITIVE/.." \
  --first-bank "$POSITIVE/template-bank/forbidden-conjunctions.json" \
  --deeper-bank "$POSITIVE/template-bank/minimized-deeper-bank.json" \
  --new-bank "$POSITIVE/template-bank/case-1392-sparse.json" \
  --comparison "$POSITIVE/template-bank/case-1392-host-universe.json" \
  --output verified-joint-only.json
sha256sum verified-joint-only.json
```

The expected SHA-256 digest is `c5eda295592e2a110c8202772d18680eb5c8554f99de0210743411c049068dd5`. Both computations concern necessary conditions for this particular 2,187-point model. The general `mo-460505` existence problem remains open.
