# Two finite values of the Hou–Zeng representation function

Both integers have exactly three registered triples. The certificate files enumerate every eligible distinct Fibonacci-plus-Catalan shift. Each composite residual has a proper divisor and every prime residual has a full list of the original index pairs in its witness report. The bound in the original conjecture remains open.

| Integer | Eligible distinct shifts | Composite residuals with a proper divisor | Registered index pairs |
| --- | ---: | ---: | --- |
| 166783506456973 | 1826 | 1823 | (22, 7), (42, 8), (60, 17) |
| 923076444540835 | 2006 | 2003 | (3, 5), (42, 13), (48, 21) |

The finite searches first optimized the actual eligible shifts at each interval endpoint under a fixed residue modulo 1938. Three adaptive stages added promising prime congruences to the best starting wheels. Duplicates were removed from the union of the terminal progressions before primality checks. The two disjoint regions yielded 58,865,124 checked integers. The terminal histogram clips all counts at four. Each region produced exactly one three-shift case, with the other tested integers having at least four shifts.

The two cases agree modulo 92,339,886. The shared residues 1 modulo 29 and 8 modulo 31 maximize the number of newly excluded offsets at both candidate endpoints when added successively to the fixed modulus 1938. The residue 38 modulo 53 excludes 10 more offsets at the first endpoint and 12 at the second.

Run `python3 reproduce.py` using Python 3, SymPy and GCC with C++20 support. This regenerates both starting wheel lists, checks their published SHA-256 digests, repeats both searches, compares both original run logs byte for byte, and audits the two certificates.
