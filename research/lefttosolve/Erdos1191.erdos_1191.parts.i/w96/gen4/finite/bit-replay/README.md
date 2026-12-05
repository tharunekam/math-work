# Independent bit checks for finite Sidon witnesses

`verify_bits.cpp` reads increasing natural marks from standard input. For each residue modulo 1,024 it tests every eligible pair and uses one bit per quotient to detect repeated values. It checks positive differences and unordered sums, including the doubles, in separate passes. It also verifies the total pair count in each pass. It uses 64-bit arithmetic and does not import the witness constructor or the sorting verifier.

`replay_bits.py` extracts the marks from a canonical witness JSON, compiles the C++ verifier, and records its full output. Each receipt includes SHA-256 hashes of the witness, verifier source and exact numeric input, along with the exit code and raw standard output and error.

```sh
python3 replay_bits.py path/to/H13.json --compare H13-bit-check.json
python3 replay_bits.py path/to/H14.json --compare H14-bit-check.json
python3 replay_bits.py path/to/H15.json --compare H15-bit-check.json
```

The bitset byte counts in the receipts give the largest allocated integer-label bitset for each pass. They exclude the input marks, buckets and runtime.
