# Five extra sites for every prime power from seven through 127

For every prime power \(7\le q\le127\), there is an integer Sidon set of cardinality \(q\) in \([1,(q-1)^2-5]\). The prime cases follow from the one-block tests and the known unrestricted \(q=7\) ruler. [Prime-field proof and replay](quartic-fifth-one-block.md)

There are eleven proper prime powers in this interval. The table gives starting exponents in the finite-field presentations already specified by the extension certificate archive. In each case the \(2q+3\) consecutive cyclic sites starting there are empty.

| \(q\) | First empty exponent | Verified number of empty sites |
|---:|---:|---:|
| 8 | 43 | 19 |
| 9 | 16 | 21 |
| 16 | 61 | 35 |
| 25 | 532 | 53 |
| 27 | 429 | 57 |
| 32 | 502 | 67 |
| 49 | 256 | 101 |
| 64 | 1,750 | 131 |
| 81 | 6,161 | 165 |
| 121 | 9,363 | 245 |
| 125 | 10,774 | 253 |

The original verifier checks the ring presentations, constructs the primitive element and certifies \(2q+2\) consecutive empty sites for an explicit phase. Running it unchanged at the two adjacent starting exponents certifies the union of the windows, of length \(2q+3\). Removing this interval from a cyclic Bose ruler of modulus \(q^2-1\) leaves \(q\) integer marks in an interval with \(q^2-1-(2q+3)=(q-1)^2-5\) sites. The finite computation establishes the indicated range. The general all-prime-power fifth-site statement remains open. [Extension archive](quartic-extension-certificates.json) · [Original finite-field verifier](verify_quartic_extensions.py)

~~~~sh
python3 -B verify_fifth_extensions.py quartic-extension-certificates.json
~~~~

All 22 field and empty-window checks passed. The replay receipt includes SHA-256 for both programs and the archive. [Extension replay program](verify_fifth_extensions.py) · [Native receipt](fifth-extensions-replay.json)
