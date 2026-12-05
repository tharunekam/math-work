# Two progressions with mean representation count below log X

Let R(n) count the ordered prime-and-index witnesses in the original Sun conjecture, including its oddness condition. There is an explicit arithmetic progression of each parity on which the average of R(n) over inputs in [X,2X] is asymptotic to κ log X, with κ strictly below one in both cases.

Both progressions have the squarefree modulus 5341989077785380451949916516822178563156492261729027774336441863285764830. For the even residue 2702353873835956587411919381559626614174024550090504230173772256294353506 the coefficient lies strictly between 0.898280668 and 0.898280669. For the odd residue 4963979284252025497692049933894778844477803660675024221781767525577242551 it lies strictly between 0.992708536 and 0.992708537.

In particular, for the even progression the lower limit of the proportion with R(n)<log n in [X,2X] is at least 0.101719331; for the odd progression it is at least 0.007291463. These bounds count integers with relatively few representations and are compatible with every integer in the progressions being represented.

## Derivation

Write φ=(1+√5)/2 and use ϕ(M) for Euler's totient. All 23 prime factors of the common modulus have a Fibonacci state return by time 720. For a residue r, let C count the pairs of indices (i,j) modulo 720 for which at least one of F_i and F_j is odd and gcd(r−F_i−F_j²,M)=1. The full enumeration gives C=34722 in the even case and 38372 in the odd case out of 518400 pairs.

The fixed-progressions first-moment formula in [FIRST-MOMENT.md](../analysis/FIRST-MOMENT.md) gives

    κ = M C / (2 · 720² · ϕ(M) · (log φ)²).

Indeed, subtract the asymptotics for the sums up to 2X and X, then divide by X/M+O(1), the number of integers in the progression in that interval. The result is κ log X+o(log X). If R(n)≥log n and X≤n≤2X, the integer contributes at least log X to the sum. Dividing the sum by log X gives an upper density of at most κ for these integers and proves the stated lower limits.

The file verify.py checks every ingredient in the finite coefficient with integer or rational arithmetic. It replays recursive Lucas certificates or trial division for each modulus prime, checks the CRT residues and the actual Fibonacci state return modulo the entire modulus, and enumerates the 720² pairs directly using gcd. It bounds log φ using a rational interval for √5 and the positive series 2 Σ y^(2j+1)/(2j+1), y=(φ−1)/(φ+1), including a geometric upper bound on its tail. Run `python3 verify.py lucas.json large-720-0.json large-720-1.json` to reproduce verified-subunit.json. The independent search used NumPy and is unnecessary for verification.
