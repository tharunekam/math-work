# Reproduce the finite interval search

The computation asks whether 41 positions among 1 through 90 can avoid every nonconstant four-term arithmetic progression. It exhausts the proposed bounds in order from 1 through 90. It uses a shorter bound only after the induction has checked it. At the last length, reflection and the shorter bounds reduce the search to 42 disjoint prefix cases.

From this directory, GNU C++ 14 with OpenMP and Python 3 reproduce the search and the independently indexed replay.

```sh
g++ -O3 -std=c++20 -fopenmp split.cpp -o split
OMP_NUM_THREADS=4 ./split targets.tsv 90 1 > reproduction.tsv
g++ -O3 -std=c++20 -fopenmp cases.cpp -o cases
OMP_NUM_THREADS=4 ./cases reproduction.tsv 90 40 0 1 > cases.tsv
python3 merge-cases.py reproduction.tsv cases.tsv --n 90 --upper 40
```

The full induction logged 47,051,718,784 search nodes. Both final runs independently enumerated the 42 prefixes, produced 29,527,983,227 nodes and found zero counterexamples. `complete-lengths-1-through-90.tsv` records the induction and `final-90-checked.tsv` records the individual prefix results. Elapsed time is machine-dependent. The checked 40-point example is in `../SharpWitness90Finset.lean`. The exhaustive C++ result is numerical evidence. The formal upper-bound theorem at 90 remains a separate Lean obligation.

For the additional positive-control test, place the witness list at `../lower/cariboni-witnesses.txt` and run `python3 known-paths.py`. Its SHA-256 is `4bcf70847ea9436a68818c2896be1180783031663f525d8b85ade8544a11c254`. The witness compilation is available from [OEIS A003003](https://oeis.org/A003003/a003003_1.txt).
