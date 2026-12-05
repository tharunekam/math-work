# An eight-input lower bound for every sextic base degree g≥3

For Q=2^g consider the two permutation powers on GF(Q⁶) with unit-circle exponent one and ground exponent either −Q or −Q². Their uniformity is exactly four for g=1 and exactly six for g=2. Both have differential uniformity at least eight for every g≥3.

The bound for g≥7 and g=5 follows from the three-trace construction and character-sum estimate in DISTINCT-TARGETS.md. The exhaustive degree-18 computation gives ten at g=3. The two new binary-polynomial files furnish eight original inputs for each inverse orientation in dimensions 24 and 36, closing g=4 and g=6. A second implementation separately searched the full tower and evaluated the original powers; scan.cpp and the tower coordinate packets preserve those independent witnesses. The binary verifier separately proves the indicated moduli irreducible and replays every point.

    python3 verify_binary.py degree24-eight.json degree36-eight.json
    node direct-small.js
