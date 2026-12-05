# A 2,049-mark witness with coefficient five-fourths

The verified increasing sequence has no repeated positive differences and obeys

$$4a_{2^k}\le 5(k+1)4^k\qquad(0\le k\le11).$$

The dyadic marks are 1, 3, 12, 319, 1,596, 7,680, 35,820, 149,258, 737,278, 2,852,409, 10,686,994 and 62,852,282. The largest ratio is exactly 5/4 at k=5. Checking all 2,100,225 unordered sums, including doubles, by a sorted heap merge found zero duplicates. This improves the tested coefficient-two envelope at horizon eleven. A coefficient-one witness through horizon eleven remains open.

The standard-library script rebuilds the exact JSON in one greedy pass. Its input is a fixed list of extra marks and the periodic residues of the Ruzsa construction with p=2011. For generator 3, period M=p(p−1), use the image of i+(p−1)((i−3^i) mod p) under multiplication by 1246271 and subtraction of 2222237 modulo M. At most one lift is retained per residue. The script tests all new sums before each acceptance.

Run `python3 reproduce_five_fourths_h11.py` to reproduce and check the witness with SHA-256 `3297f189126f932f470876941bd7afdf5c81298ed868356a31c80d2a6013c878`. Pass an output path to write the reconstructed JSON. The numerator and denominator of the empirical cap are explicit in the JSON. The parent theorem's quantified coefficient remains an integer.
