# Degree 48 has one differentially 4-uniform power-permutation orbit

The ordinary finite computation gives **a(48)=1**. Among the 109,586,090,557,440 units modulo 2⁴⁸−1, only the 48 Frobenius rotations of inversion have differential uniformity at most four. In even dimension every unit power gives four equal derivatives on GF(4) at input difference one, so “at most four” and “exactly four” agree here. The finite upper bound below uses explicit six-input obstructions. The existing official Lean receipts apply to its degree-16 and degree-24 premises.

## Subfield restrictions and normalization

Put Q=2²⁴, K=GF(Q), L=GF(Q²), and M=Q²−1. A nonzero input increment scales to one for a monomial. Multiplication of the exponent by two applies a bijective Frobenius to the output. If k divides 48, the restriction to GF(2ᵏ) uses the exponent modulo 2ᵏ−1, which remains a unit. Any six-input subfield obstruction is an ambient obstruction. The degree-16 and degree-24 results assert that the only allowable restrictions there are the respective full inverse Frobenius orbits. See [degree 16](https://github.com/tharunekam/math-work/actions/runs/47328911135) and [degree 24](https://github.com/tharunekam/math-work/actions/runs/47338355337).

Rotate d to make s=d modulo Q−1 equal to −1. The only further rotations preserving s are 0 and 24, since two has exact order 24 modulo Q−1. Modulo Q+1, these rotations identify r with −r. Use 1≤r≤Q/2. On GF(256), the degree-16 projection of d must be inverse because GF(256) is already in K. Hence its allowed degree-16 rotation −2ʲ has j≡0 modulo 8, giving either 0 or 8 among the sixteen shifts. The two reduce to −1 and +1 respectively modulo 257. Conversely −1 is already fixed modulo 255 by s, and 65535=255·257 with coprime factors. Thus r≡±1 modulo 257 is both necessary and sufficient for the degree-16 condition at this stage.

Since Q+1=257·97·673, the full number of projected r up to sign is φ(97·673)=96·672=64,512. The CRT determines each d uniquely modulo M. The replay explicitly tests all sixteen rotations modulo 65535, independently of the generating code's mod-257 test. Before projection there are 2,283,043,553,280 unit Frobenius orbits in the ambient field. Every such orbit contains 48 elements, since a unit may be cancelled and two has order 48 modulo M.

## Certificates

On the base slice, inversion at difference one has one interior pair at b≠0 when tr(1/b)=0 and an additional boundary pair {0,1} at b=1. On the relative-trace-one slice, let z generate the norm-one circle and let hⱼ=zʲ+z⁻ʲ. The inputs 1/(1+zʲ) and its translate give the common derivative with square b²=hⱼhᵣⱼ, because the base power is inversion. As j runs from 1 to Q/2 these are all distinct trace-one pairs. Searching 565,445,134 trace-one pairs and including the base pairs at each output found explicit triples at 64,509 of the 64,512 projected slopes. The certificate stores the actual six inputs as three even integer representatives and their XOR-with-one partners. The `pairs_tested` field counts the trace-one pairs examined before finding the row or exhausting that slice.

| Surviving slice slope | CRT exponent | Final result |
|---:|---:|---|
| 1 | 281474959933439 | Inverse rotated by the relative Q-Frobenius |
| 256 | 140735332483199 | Six inputs at output 25099908 |
| 65536 | 140187724185599 | Six inputs at output 8231792096707 |

For r=256 the fortieth output Frobenius rotates the exponent to 1+8,355,839·(Q+1), so the power is xN(x)⁸³⁵⁵⁸³⁹. The fixed-imaginary-output method in [NORM-SLICES.md](../quadratic-census/NORM-SLICES.md) gives three pairs at a common output. Inverting this permutation and applying the twenty-fourth Frobenius gives the r=65536 exponent. The table contains a direct six-input obstruction for this exponent as well. Independent scalar binary arithmetic verifies both rows; the C++ verifier checks them again against the same arithmetic definition as the other 64,509 negatives.

For the survivor, inversion gives at b=1 the two binary boundary points and the two nonbinary GF(4) points. Off those boundary inputs inversion reduces to x²+x=1/b, with at most two solutions. Thus its maximum is exactly four. In particular, for every positive multiple n of 48, all uniformity-four permutation exponents reduce to an inverse Frobenius rotation modulo 2⁴⁸−1, must have binary weight at least 47, and comprise at most 1/2,283,043,553,280 of the unit residues. The weight follows from folding bit positions modulo 48 and resolving carries, neither of which increases the bit count. The density uses equal-size fibers of unit-group reduction along a divisor of a Mersenne number.

## Reproduction

Use a C++17 compiler supporting x86 carryless multiplication and Python 3. The polynomial basis has binary modulus 0x100001b. In a packed input or output the low 24 bits represent A and the high 24 bits represent B in A+Bω, with ω²+ω=2097152. The independent replay uses a separate bytewise long-division reducer for this polynomial and multiplies the two extension coefficients directly. It checks the base trace of η, the complete projected inventory, the distinctness of each group of six inputs, and all reported direct powers in L.

```sh
c++ -O3 -mpclmul -std=c++17 sieve.cpp -o sieve
c++ -O3 -mpclmul -std=c++17 norm.cpp -o norm
c++ -O3 -mpclmul -std=c++17 replay.cpp -o replay
python3 parameters.py
./sieve > slice.csv 2> slice.log
./norm > final.csv 2> final.log
python3 inverse_witness.py
./replay slice.csv final-both.csv
```

The negative witnesses suffice to establish the upper bound even without repeating their search. Rebuild `replay` and run the last line against the supplied data. If using the compressed certificate stream, first run `gzip -dc slice.csv.gz > slice.csv`. No test of the relative-trace-one formula is needed to trust the encoded six-input obstructions once the independent direct replay has passed.
