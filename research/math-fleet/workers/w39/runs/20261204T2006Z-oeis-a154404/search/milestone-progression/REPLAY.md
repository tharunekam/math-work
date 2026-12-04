# Finite Hou–Zeng progression experiments

For each integer in the three complete progressions, the C++ classification found at least five distinct odd-prime shifts. The independently replayed witness stream checks one valid representation per integer. The three progressions contain 7,311,510 distinct integers after subtracting the overlap of 74,541 between B and C. All ranges are bounded and all integers exceed 50 trillion. This evidence leaves the universal conjecture open.

Use Python 3 with SymPy, NumPy and SciPy. Compile the C++ tools with GCC and C++20. The witness stream has one little-endian uint16 per progression integer in increasing order. It indexes the sorted distinct eligible shifts at the run's upper bound, starting with index zero. The three large generated streams can be reconstructed byte for byte using the commands below. Their SHA-256 digests are in the three independent witness audit files.

```sh
g++ -std=c++20 -O3 -march=native best_wheels.cpp -o best_wheels
g++ -std=c++20 -O3 -march=native progression_sieve.cpp -o progression_sieve
g++ -std=c++20 -O3 -march=native progression_exact.cpp -o progression_exact
python3 verify_candidate.py test ./progression_exact
python3 verify_candidate.py test ./progression_sieve
./best_wheels 99999999999999 1921 1938 50000000 127 24
./best_wheels 500000000000000 1921 1938 50000000 127 24
python3 audit_best_wheels.py optimal-wheel-100t-50m.json optimal-wheel-500t-50m.json
./progression_exact search 50000000000001 99999999999999 7575625 17160990 113 5 A.u16
./progression_exact search 50000000000001 99999999999999 21453643 23130030 113 5 B.u16
./progression_exact search 50000000000001 100000000000000 1308133 21637770 113 5 C.u16
python3 audit_exact_progression.py exact-best-100t-A.jsonl A.u16
python3 audit_exact_progression.py exact-best-100t-B.jsonl B.u16
python3 audit_exact_progression.py exact-best-500t-C.jsonl C.u16
```

The segmented runs rank every member of each indicated progression by modular screening. They then compute exact lower bounds on the explicitly recorded shortlist. Their histograms clamp all outcomes at five. The separate 196-value fixture compares both its full prime and modular-score histograms to a direct Python calculation.

```sh
./progression_sieve search 1000000000000000 1010000000000000 84946903395355 510510 113 2003 1500000 750000 5
./progression_sieve search 50000000000001 250000000000000 474054960312427 9699690 113 2003 2000000 1000000 5
./progression_sieve search 50000000000001 100000000000000 474054960312427 1742262 97 1501 1600000 800000 5
./progression_sieve search 50000000000001 50000100000000 84946903395355 510510 97 1201 1000 1000 100
python3 audit_progression_fixture.py progress-test.jsonl
```

The mixed integer optimization found a progression that covers all 24 exceptional shifts in six four-representation examples. Every one of the 3,351 class members in the specified interval has at least 17 distinct prime shifts. This run enumerated every shift for every integer. The small included witness stream additionally verifies a direct representation for each integer.

```sh
python3 cover_exception_groups.py 2=1,3=1,17=0,19=2 250000000000000 53 0 0 20261204 35
python3 inspect_covered_progression.py cover-union24.json 50000000000001 1000000000000000 class24-witnesses.u16
python3 inspect_covered_progression.py cover-union24.json 50000000000001 1000000000000000 class24-witnesses.u16 --verify
```
