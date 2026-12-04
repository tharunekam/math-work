# Math04 archive integrity

**Verdict.** The staged directory contains exactly the 53 files identified by the frozen manifest, totaling 272,186 content bytes. Each staged file was reread byte for byte after extraction. The original independent publication review records an empty list of open issues. No archive-integrity blocker was found.

| Verified object | UTF-8 bytes | SHA-256 |
| --- | ---: | --- |
| Decoded capsule | 355,092 | `38baed8490035b2b44c91ab5cc7dc1c945f9785991848792133deb3edfc6f379` |
| Wire | 297,887 | `4399a8ee6e32b4758a77f7194ccc7b2e0140a42db879ef18cf17ad34e5aa5350` |
| Manifest | 15,216 | `bb2f9039125455cb45f247c3345e7810a300f258c21fb0b221cca67d80c7d7b2` |
| Publication review | 6,559 | `ac1ab61e8e983a53368675b9e37f0c663b63809ef50e84d773d854186a6b86a7` |
| Publication plan | 7,138 | `1f75394a8d5f9808f243c6366dcb628226812196181a4397e39096bdddd3bea6` |

The outer byte count and SHA-256 match the supplied recovery reference. The wire SHA-256 also matches its separately supplied reference. All four component lengths and hashes match the records in that capsule. The publication review independently records the same wire and manifest digests.

All 53 wire elements have unique safe relative paths, type `blob`, and mode `100644`. Every file lies beneath `research/math-fleet/workers/w05/runs/20261203-totient-preparation/`. Manifest and wire path sets agree. For each file the UTF-8 byte count, SHA-256, and Git blob ID computed from the standard length-prefixed Git object match the manifest. The two internal checksum lists contain 52 and 6 entries respectively, all verified. The staged set contains no STATE or CONTROL file, links, or additional metadata. A scan for private task and session identifier formats, private chat links, private workspace prefixes, and common credential patterns found no matches.

The earlier review records that the earlier reviewers removed a private directory prefix from two public compiler logs and verified the archived prime verifier’s runtime-path overrides. Those resolutions are already reflected in the frozen inputs. This check authenticated the archived evidence without running its software or replaying the mathematics. Its result covers local archive integrity. Remote publication and any resulting commit require separate evidence.

Public files are under `staged-public/` in their original repository hierarchy. The four exact component documents are under `private/integrity-components/`, outside the staged directory.
