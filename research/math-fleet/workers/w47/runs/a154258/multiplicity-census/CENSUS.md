# Exact ordered and distinct-prime representation census

For each n in the stated interval this calculation counts every representation n=p+F_s+F_t² with p an odd prime, s,t≥2, and F_s or F_t odd. Counting each eligible shift once gives the number of distinct primes. Weighting each shift by the number of its ordered index pairs gives the ordered count. The four histograms separate input parity and convention. For each nonempty bucket the columns give the exact count of representations, number of integers, smallest integer and largest integer. Each CENSUS line gives endpoint, input parity, ordered flag, total shift weight and sum of counts.

The C++ checker stores the odd-prime sieve and opposite-parity shifts as base-65536 digits. Integer multiplication gives their convolution without rounding. The sum of the shift coefficients bounds every coefficient of the entire product and is checked to fit a digit, precluding carries. The Python verifier separately constructs an ordinary Eratosthenes sieve, directly adds the shifted arrays, and checks every bucket and extremum. Endpoints are inclusive. All inputs start at 5.

Through one million the only n with a single distinct prime are 5 and 6, and the only inputs with exactly two are 7, 8 and 11. The greatest n with just three distinct primes is 136931. Every n from 136932 through 1000000 has at least four distinct prime summands. The total numbers of distinct-prime witnesses are 11762988 on odd inputs and 12010779 on even inputs. Ordered totals are 12453222 and 12698012, respectively. These are finite computational results.

Executed commands:

```sh
g++ -O3 -std=c++17 -Wall -Wextra -Werror census.cpp -lgmpxx -lgmp -o census
./census 1000000 > 1000000.txt
python3 verify.py 1000000.txt
```

Both computations exited 0. Independent verifier stdout: Independent shifted-array census agrees for every bucket through 1000000.
