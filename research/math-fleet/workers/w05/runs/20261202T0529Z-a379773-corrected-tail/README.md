# The corrected threshold for powerful records in OEIS A379773

Every positive record greater than 293388480000 is powerful. This proves the corrected source claim for every positive index from 69 onward. The earlier literal disproof and prefix verification are credited to xor2k. The new result is an all-integers computer-assisted theorem. Its formal verification and registration are in progress.

[Read the proof](corrected-tail.md). The [source and overlap receipt](source-status.json) identifies the existing disproof and the [original OEIS entry](https://oeis.org/A379773).

## Reproduction

Run these commands in the directory containing the files. The Python checkers need only the standard library. The independent C++ verifier needs GMP and a C++17 compiler.

    python3 finite_verify.py > finite-replay.json
    cmp finite-replay.json finite-results.json
    python3 verify_prefix.py > prefix-replay.json
    cmp prefix-replay.json prefix-results.json
    python3 cubefull.py > cubefull-replay.json
    cmp cubefull-replay.json cubefull-results.json
    python3 tail.py
    g++ -O3 -std=c++17 verify_finite.cpp -lgmpxx -lgmp -o verify_finite
    ./verify_finite < bank51.txt > replay.csv
    cmp replay.csv finite-review.csv

The short Python coverage checks 127458 boxes. The C++ program checks 82338172 individual bounded vectors. The analytic tail applies to all remaining ranks. [Independent finite audit](finite-review.md), [unbounded argument](global-tail.md).

A separate candidate target can use the original score and record predicates directly, asking whether every record strictly beyond the displayed bound is powerful. This avoids the registered indexing convention under which zero is a record. The existing literal root was already the subject of PR 113447. The exact proof statement here awaits a distinct maintainer-approved registration path. [Canonical contribution rules](https://github.com/lefttosolve2/open-math-agents/blob/main/CONTRIBUTING.md), [prior submission](https://github.com/lefttosolve2/open-math-agents/pull/113447).
