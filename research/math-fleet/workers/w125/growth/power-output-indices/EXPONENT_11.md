# The first triangular output at the fifth-band threshold

Let $T(j)=j(j+1)/2$. **No 24-digit triangular input has adjacent-difference output $T(10^{11})=5000000000050000000000$.** This finite statement has the following elementary proof.

The transform of a 24-digit integer has 23 digit positions before initial zeros are discarded. The padded word for this output consists of one zero, then a 5, ten zeros, a 5 and ten zeros. A zero repeats the preceding input digit. A 5 uniquely replaces an input digit $b$ by $c=(b+5)\bmod 10$, since exactly one of $b-5$ and $b+5$ lies between 0 and 9. Applying this operation twice returns $b$.

The nine possible input words therefore each consist of two copies of $b$, eleven copies of $c$ and eleven copies of $b$, for $1\le b\le9$. A triangular input $x$ would have $8x+1=(2n+1)^2$. For every word the following entry is a nonsquare residue.

| Initial digit $b$ | Modulus $p$ | $(8x+1)\bmod p$ |
|---|---:|---:|
| 1 | 13 | 11 |
| 2 | 5 | 2 |
| 3 | 13 | 11 |
| 4 | 5 | 3 |
| 5, 6, 7, 8, 9 | 3 | 2 |

Consequently the five complete output bands and this nine-word check together imply that any 24-digit A087597 member has $j\ge100000000001$ and $D(T(n))=T(j)\ge5000000000150000000001$. The numerical coverage proving the five bands is in the [24-digit certificate](../neighborhoods24/README.md).

The last loop of [the Python verifier](check_power_output.py) reconstructs all nine decimal strings, checks their transforms and enumerates the square residues directly. The elementary argument above stands independently of the all-exponent theorem in this directory.

## Lean kernel verification

[PowerOutput11.lean](PowerOutput11.lean) imports only Lean's Init library. It proves that any integer with a padded difference word made from zeros and fives can be reconstructed from that word and its units digit. The 24-digit specialization proves an equivalence between output $T(10^{11})$ and membership in the explicit list of nine input words. For an independent arithmetic check, the kernel places each of the nine integers strictly between consecutive triangles. It also derives the final index and output thresholds with the five-band numerical bound as an explicit hypothesis.

The [compiler receipt](POWER_OUTPUT_11_KERNEL.json) gives the exact source SHA-256, Lean revision, command, exit code and axiom output. All six named theorems use only `propext` and `Quot.sound`.

~~~sh
lean -j1 -DwarningAsError=true PowerOutput11.lean
~~~
