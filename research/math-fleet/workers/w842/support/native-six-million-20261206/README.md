# Native replay of the six-million extension

Independent support replay of the existing W842 mathematical certificate, not a new theorem, stock Lean result, or filing. Original worker commit 9774c87a05b1dda36b491f89a84f861afc1aa2d3, under paired/large-target-sieve/affine-strip. The original construction and its prior credit (Stacey–Weidl, Ranđelović, ordinarybob and the other named contributors) are unchanged.

Original source Git blob d32f73bdb6193f6ce80fa2dabba30f8bb6b202dd was materialized and checked with git hash-object. Its exported generateEndpoints reproduced the original 8,344-byte CSV exactly (Git blob ea8dfb82d1b530b0ffdad91969b22138398b612e). The expected output is the original verified-six-million.json (Git blob 27a3c220037cf6f1f3f25f17a11b7df7dd5202e8). The first native run produced the complete expected stdout but its outer process launcher timed out before collecting exit/timing. The second bounded native run, using replay.py, captured actual exit 0, empty stderr and 40.37839718499998 seconds; stdout matched the expected original byte for byte. Both stdout files are included.

All 520 consecutive target slabs and all 129,712,478 residual gap checks passed; the endpoint SHA256 is c71984fb064ea37d2ca692476eb5020f1b5890183fe391a2654fc108242fdd42. This independently corroborates the finite arithmetic component of the existing all-total cutoff 6,000,000, conditional on the preceding constructions. It is not verification of the full coloring conjecture in Lean.

Run python3 replay.py in this directory with Node installed. The support branch is disjoint from the root worker.
