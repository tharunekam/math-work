# Budget-14 six-subset screen for nine defects (partial)

Reused exactly the earlier budget-parametric source computations/w67_pg_six_budget13.cpp (blob 2b5d47ae5b99c67b7e95f35053d0c931cb3b7f16; SHA-256 c0a793e911aeebc7210b4122e921396a22e8ede7abffb5caed34f0c8b91814e8). The local source hash was independently checked. See pg-six-budget13.md for the orbit and branching completeness argument. This is a different budget, not a repeat of the budget-13 computation.

Compiled with g++ -O3 -std=c++17 six14.cpp -o six14 (g++ Debian 14.2.0-19), exit 0. Ran timeout 90 ./six14 14 100000 > six14.stdout, exit 0. Actual complete stdout (92 lines) is archived beside this note: SHA-256 82f2db9b97d8d178a138008f761d27181a86892e4a45bc0c90cf3140a49bda79; blob e1fb92a860650847b25482ba0ff3158cef49d6ef.

Out of 4178 classes, 4087 are excluded (20,031,076 labelled masks). 80 are feasible for the relaxed old-row problem (303,576 labelled masks); 11 remain unknown (23,868 labelled masks). Keep ALL 91 classes for the hereditary filter, including the unknown ones, or resolve only the unknowns with a larger cutoff. No new unrestricted bound or complete nine-defect exclusion follows. The finite search uses the conditional budget-14 conclusion from pg-nine-joint-budget.md. The 327,444 surviving labelled masks provide a conservative next extension input.
