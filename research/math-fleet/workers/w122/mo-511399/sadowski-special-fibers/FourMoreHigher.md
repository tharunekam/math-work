# Four more large parameters in Sadowski's five-input family

For the two seeds 4 and 47 of the recurrence t′=1057t+184s+736, s′=6072t+1057s+4232, the ninth and tenth iterates each give exactly five positive integral inputs through 10⁷⁰⁰. The coefficient triple is (1,12t+7,12t²+19t+8). All five inputs and exact ordinates are in `fourteen-higher-summary.json`.

| Seed | Index | Parameter t | Rank upper bound | Admissible squareclasses | Norm candidates |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 9 | 3961925204589242672823462633484 | 5 | 16 | 28 |
| 4 | 10 | 8375508008364435204531524579110292 | 6 | 32 | 14 |
| 47 | 9 | 40219453269848156670706572103007 | 5 | 14 | 15 |
| 47 | 10 | 85023905187169377130853167134107791 | 5 | 14 | 17 |

Together with the ten earlier fibers at indices 4 through 8, these fourteen curves have 255 admissible squareclass triples and 354 norm candidates in the projections. Each curve gives five inputs in the specified range. The earlier all-height argument for the first parameter on seed 4 is in [HigherPellFibers.md](HigherPellFibers.md).

Each replay verifies the recurrence, proves primality of every supporting factor in PARI, reconstructs every required integer factorization, recomputes all local images and the admissible integral squareclasses, then recomputes every norm count and verifies each cubic ordinate. The first projection selects candidate convergents using their complete-quotient norm. The second checks the direct norm equation and can screen it modulo 65521. The GMP implementation agreed with the two Python implementations on 324 finite norm searches. The four-record compressed packet is `four-higher-audits.json.gz.b64` with gzip SHA-256 b5ed287061f19894617daa9b057690bcb255c95b82a4e4a812742297c989149d.

To replay, extract the three data entries per fiber to higher-descent-SEED-INDEX.json, higher-projection-SEED-INDEX-700.json and higher-audit-SEED-INDEX.json. Compile `g++ -std=c++17 -O3 norm_streams.cpp -lgmpxx -lgmp -o norm_streams` and run `python replay_higher_known.py SEED INDEX --native`. Omitting the final flag uses direct integer squaring on every convergent.
