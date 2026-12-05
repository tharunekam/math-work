# Disjoint fifteen-shift progression

See ../cofactor-family.md for the exact necessary conditions. This is not a global exclusion. On the progression n=20952672380640(17v+6), v=100000000..636870911 inclusive, all 536870912 indices were sieved at the 15 listed shifts, with independently implemented periodic-bitmask and NumPy slice sieves. Both recovered the same ordered 1981 survivors. All 1981 had an exact strong-base-2 compositeness witness for a required cofactor, independently recomputed by modular exponentiation. No certified prime tuple and no full witness. Rejection shift counts: 1:1420, 2:419, 3:107, 4:23, 5:6, 6:4, 8:1, 10:1.

Reproduce in this directory:
```sh
python extended_chain.py --output /tmp/w49-15
python extended_chain.py --output /tmp/w49-15 --replay
```
Python 3, NumPy and the system factor command. certificates.py is the unchanged hardened prior helper. Output result.json and replay.json are archived here; regenerate the exact uncompressed evidence packet and compare SHA256 3216e1951a38d433a44808e94143c1528132f29a9a7d705048d55e3ddcaa7fda. Gzip file SHA256 5791092ea0cc137b97d3bf45d02dc68261ddd2aff1f7711ce0f61a26f3bd7dc3 (gzip bytes may depend on version). Source SHA256 e212ac300e224a257bd2f18e2caacc78252a8f8eb6df2f6ac2e076539bd4d637. No Lean formalization of the fifteen-shift equivalences yet. Next untouched index 636870912; do not repeat this range.
