# Additional exclusions from translated planes

The 873 short directions passing the original direct test were each considered on the bare specimen. Thirteen further short assumptions contradict the translated-plane size constraint. Two force another already excluded short direction. This yields **126 impossible projective short directions** after including the earlier 110 and direction 1446. Physical 28-point evidence is available for all fifteen new exclusions. The archive `short-domain/physical-translated.json` at `0e13f01feaf4f2b0bc80fafb30547e15640a0907` contains fourteen. The separate period argument for 320 is at `d3ed26cd97ebc1fba223c38648b4bebdcd533a5b`.

| Necessary tests applied cumulatively | Signed hosts excluded | Signed hosts remaining |
| --- | ---: | ---: |
| Earlier sparse obstructions | 448 | 166,628 |
| Direct short-direction proofs and earlier rules | 33,344 | 133,732 |
| Complete single-direction tests, including translated planes | 39,720 | 127,356 |
| Implications from a required short to a prescribed nonzero defect | 39,816 | 127,260 |

The compiled class result for direction 320 and its separate affine-period proof agree. This one direction occurs among the four required shorts of 528 signed hosts. Of these, 464 passed the preceding direct and historic sparse tests. Its full contribution is included in the 39,720 row.

The last line removes **96 specific single hosts** that pass the preceding tests. There are 32 witnesses in each direction of the implication between 423 and 460, and 16 in each direction between 870 and 884. They belong to orbits 5 and 21 respectively. In orbit 5, signed positions 1077 through 1080 assign zero to direction 423. Their sums at direction 460 are 1144, 1144, 2045 and 2045 in signed case order, contrary to the required short there. The ledger contains every signed case ID and its actual nonzero sum. An independent reconstruction from the physical translated lines found an oversized triangle for **each of the 96**. It verified 25 separate forced joins for each triangle, 2,400 joins in all. These exclusions concern candidates of specimen 323. All 36 native orbits still have candidates. Orbit 3 has the fewest survivors, with 2,568.

## Replaying the final masks and physical evidence

Use the same `CANONICAL`, `POSITIVE`, and `JOINT` locations as in `REPLAY.md`. Set `SHORT=$POSITIVE/short-domain`. The raw translated-plane outputs can be recovered from the immutable compact transcript at `d8cd1f1271db0a0ebe78e55b997294de93115565`. All fourteen recovered interval hashes are checked. Set `CHECKER` to the shared library compiled from the pinned C++ source. This build used x86-64 Linux and Debian GCC 14.2.0-19.

```sh
g++ -O1 -std=c++17 -shared -fPIC "$CANONICAL/check-plane-classes.cpp" -o checks.so
CHECKER="$PWD/checks.so"
sha256sum "$CHECKER"
python "$JOINT/unpack-class-census.py" "$SHORT/translated-census.json" ./class-intervals
T="$PWD/class-intervals/planes-complete.json"
```

The expected binary SHA-256 is `9fbfb6803f5eccec9aedb331b36b5b53115e0ca432a5ed960a492ec2bf4a3862`. To replay every positively rejected class assumption and independently compute the native masks, run these commands.

```sh
python "$JOINT/replay-global-short-rejections.py" \
  --canonical "$CANONICAL" --geometry "$POSITIVE/.." --binary "$CHECKER" \
  --direct "$SHORT/direct-census.json" --translated "$T" --output class-rejections.json
python "$JOINT/verify-period-hosts.py" \
  --canonical "$CANONICAL" --geometry "$POSITIVE/.." --direct "$SHORT/direct-census.json" \
  --translated "$T" --direct-hosts "$JOINT/short-host-census.json" \
  --period "$SHORT/period-320-certificate.json" --output unary-hosts.json
python "$JOINT/verify-host-short-implications.py" \
  --canonical "$CANONICAL" --geometry "$POSITIVE/.." --checker "$CHECKER" \
  --direct "$SHORT/direct-census.json" --translated "$T" \
  --unary-hosts unary-hosts.json --output arrows.json
python "$JOINT/reconstruct-arrow-hosts.py" \
  --canonical "$CANONICAL" --geometry "$POSITIVE/.." --checker "$CHECKER" \
  --arrow-receipt arrows.json --output physical-arrow-hosts.json
```

The generated files correspond in order to `replayed-global-short-individuals.json`, `combined-class-period-hosts.json`, `local-implication-hosts.json`, and `reconstructed-arrow-hosts.json`. The `remaining_hex` field in each orbit of the implication ledger selects the final 127,260 available signed host IDs under these tests. The final physical receipt has SHA-256 `88f23b5e8e11d4f9b98feb4cb8a7312a614e45babf92e8f75cfc76165880647f`.
