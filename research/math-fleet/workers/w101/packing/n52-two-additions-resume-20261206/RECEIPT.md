# N52/198 independent boundary search — 2026-12-06

Scope: original 32-label inventory, original corners 40,43,47,51, remove one original noncorner boundary label, add two interior labels. Continue the exact portfolio of 11,791 oriented domains from 08a8291c31a616201a0258218c83def395ecf378 / 929abfc6544bbd3bda441ea0670d1f9576a516dc. No prior completed domain repeated. Prior summary Git blob 77215df3154221a1666dd421a3494fd58bbe305f. New domains exactly the complement of prior summary completed_domains within indices 0..511 (224). Cumulative coverage exactly indices 0..511 inclusive; next starts at index 512.

Native exact computation:
- 224 driver processes exit 0; 95,744 nonoverlapping boundary frames, every per-domain total matched the prior independent permutations/direct-intersection audit.
- 35,714 line exclusions, 60,004 initial conclusive DFS failures, 26 deferred at 4,000-node budget. All 26 deferred replayed at cap 100,000, exit 0, all conclusive DFS failures.
- 4,240,202 initial DFS visits + 143,782 replay visits; zero complete tilings found.
- Every deferred boundary frame independently cell checked (683,588 cells); 256-cell positive control passed; 1,000 direct-vs-optimized line-screen controls matched (484 true, 516 false).
- Cumulative 230,756 excluded frames, 512/11,791 oriented domains complete, 11,279 remain, no outstanding deferred cases.
- No Lean proof or stock acceptance claimed; restricted integer-frame family only.

Source: new base.cpp Git blob 0b3a126114f475c039b649f2551ee74a02aae3a8, SHA256 0b434919e5f4f7c7a75a34f060bc67e07b71fa3dba6c3e847a90cfcaab3980eb, committed 830ee656cd21bde32d6441c462b39c67a06d407a and read back. Driver blob 54667890ec148509e7ec25c0cf36cd452e349ad7, replay blob 0581280758fdf4a9b23a87bf99bb5b069776a898 match previous worker sources. Only initial check replaced line by fastline; unchanged DFS. Identical consecutive rows need one test; columns need a test exactly where any row changes occupancy (plus column zero), because otherwise consecutive column patterns are identical. Each test computes necessary sums of widths using each available label at most once.

Reproduction: copy prior driver.cpp, replay.cpp, census.py, seed.txt, audit.cpp and summary.json (save as prior-summary.json); regenerate domains.txt by census.py and independent prior audit by audit.cpp. Exact domains.txt SHA256 a4a7c15419a188bdaaf1e376a05d15f63a0b2575f23ddcfabb2794f8b14ab88f; prior audit.log SHA256 24418afa6694ddeca829f2c3beea9ac13e0949133fe5c02e7a3436295adf880e. Compile g++ -O3 -std=c++17 driver.cpp -o driver and g++ -O3 -std=c++17 replay.cpp -o replay with new base.cpp in same directory. For each i in sorted(set(range(512))-set(prior_summary["completed_domains"])), execute ./driver i 4000, save stdout, stderr and exit. Extract every UNKNOWN frame through END; run ./replay frame.txt 100000. Check all FINAL counts, no solved, all deferred conclusively resolved, and compare each tried count with prior independent audit. Positive control ./driver control. The attached execution archive retains exact executed scripts and raw logs plus independent verification.

Full local archive w101-n52-two-additions-resume-20261206.zip SHA256 109633ecc9b11d226c738b449322f2f8eb34ba69110f92e37112d9727c04c846; manifest SHA256 d8a8cc31c36571f043f762c66adeb44a0d7c8519b1fe9f5dcc5206cc690a2d60; summary.json SHA256 923f97ba01681c573f1f5fe8a8081116a642d3fa6b201d5596ea8e73f789b031. Full raw logs not uploaded to GitHub. Existing W101 owner retains integration/publication rights.

Canonical read at 085e0d8c87e1ce2589174a8faaf9d899f8c4782d: registered R1 blob b07d4e2eddfa1a7713bb196003e7c4c083f3cd43 present; H2 proof absent. No new filing or ownership change. No witness obtained.
