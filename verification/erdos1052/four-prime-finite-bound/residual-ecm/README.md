# Two-stage ECM on the pure residual components

For each of the prime indices 2657 and 3761, the two inputs are

$$
 N_- = 2^p-2^{(p+1)/2}+1,\qquad
 N_+ = (2^p+2^{(p+1)/2}+1)/5.
$$

Their product times 5 is $4^p+1$. The normalized inputs are coprime and prime to 5. The receipt records SHA-256 of each positive input in lowercase hexadecimal, without `0x` or a final newline.

## Reproduction

Run these commands from this directory on a host with Python, SymPy, a C++17 compiler and GNU MP.

```bash
python run_sympy.py pilot-replay.jsonl 400 4000 11 17
g++ -std=c++17 -O2 -Wall -Wextra -o ecm-gmp ecm.cpp -lgmpxx -lgmp
python capture.py replay-initial 2000 40000 residual 13 19 23 29 31 37 41 43
python capture.py replay-medium 10000 400000 residual $(seq 81 112)
./ecm-gmp 400 4000 test 11 17 23
patch -o ecm-controls.cpp ecm.cpp < control-input.patch
g++ -std=c++17 -O2 -o ecm-controls ecm-controls.cpp -lgmpxx -lgmp
./ecm-controls 400 4000 n=1000036000099 11 17 18
```

The GMP program uses Suyama's parametrization and Montgomery differential additions. Stage 1 multiplies the point by every maximal prime power at or below B1. Stage 2 represents each prime between B1 and B2 as $420k\pm j$, with odd $j\le 209$, and takes the gcd of the product of the projective cross-differences against the input. The doubling and addition formulas use projective X and Z throughout. The TSV columns are exponent, wing sign, divisor removed, sigma, B1, B2, setup gcd, stage-1 gcd, stage-2 gcd, proper factor (1 if absent), and elapsed CPU seconds. NA identifies an unexecuted stage. Whole-input gcds remain visible separately from proper factors.

For a positive independent control, use the semiprime 1000036000099, equal to 1000003 times 1000033. With B1=400 and B2=4000, sigma 11 yields 1000033 at stage 1. Sigma 17 and 18 yield 1000003 and 1000033, respectively, at stage 2. The stock SymPy implementation with its GMP backend reproduces all these gcd values. The Debian GMP-ECM 7.0.5 binary also recovers 1000003 at stage 2 with sigma 17.

The stock binary and its matching library were extracted locally from Debian's `gmp-ecm` and `libecm1`, both version `7.0.5+ds-1` (`amd64`). The SHA-256 hashes of the two Debian packages are `749207630a6f7802d21e9ab541bcffd1113f96ebc2d4cf8cb13ec2010604d5d0` and `e70ed11412c03b5292b21195ebe41f4b59056d859eab3cc5f1aa5c53697eea40`, respectively. The stock driver logs the exact curve parameter, bounds, return code and raw output for each input and stops at the first proper factor.

A gcd of 1 records a result for a specific curve and bounds. These finite trials provide no upper or lower bound on a surviving prime factor.
