# Integral inputs across every regular Pell index

For n=2,3,4,5 write (n+√d)^k=V_k+C_k√d with d=n²−1. For fixed i,j put a=C_i² and b=C_j². The section r=(C_k²−a−b)/(ab) is integral precisely on the index residue classes in free_index_congruence.py. This note examines every positive integral input x on the full cubic at these indices, including points outside the known section group.

The CRT program walks the invertible modular Pell recurrence modulo each prime power exactly dividing ab and joins the classes for C_k²≡a+b. For each surface the runner chooses a multiple M of the CRT period. At any prime p with C_M=0 and V_M²=1 modulo p, C_k² is periodic with period M, and C_(-k)²=C_k². The C++ program keeps a bit for every eligible reflected index class. It removes each class for which (1+ax)(1+bx)(1+C_k²x) is a nonsquare modulo at least one of the selected primes. An empty bitset excludes that height for every eligible index. The known seed must retain every index bit. The prime limit is 12000.

All sixteen surfaces support the regular section at infinitely many indices. For each n the two cohorts (i,j)=(2,3),(3,4) retain only d for every 1≤x≤30000000. In the other eight cohorts only the following heights survive through one million. In every cell these are exactly the x for which 1+bx is square. The repeated-coefficient fiber k=1 accounts for all of them.

| n | Survivors for (1,3) | Survivors for (1,4) |
|---|---:|---:|
| 2 | 265 | 141 |
| 3 | 113 | 77 |
| 4 | 61 | 17 |
| 5 | 41 | 17 |

The file regular-index-uniform-million.jsonl gives all sixteen counts and conventions. The file regular-index-30million.jsonl gives the eight complete larger tests. UniformIndexReceipt.jsonl records every surviving height of each one-million pass and its modular parameters. Reproduce the computation with these commands in this directory.

```sh
c++ -O3 -std=c++20 pell_index_masks.cpp -o pell-index-masks
python regular_index_run.py 1000000 > regular-index-uniform-million.jsonl
python deep_index_run.py 30000000 regular-index-uniform-million.jsonl > regular-index-30million.jsonl
```

FreePellIndex.lean verifies the scaled square identity for the regular section and the modulus-eight obstruction. Its independent kernel run used Lean 4.33.1. SquareClassCompletions.md gives the unconditional bound of two indices for each surviving auxiliary input across all heights.
