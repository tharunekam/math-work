# Tenth surviving CP40 word

For the word `0210200120210`, marked sites `[0,1,4]` and mask 19, W05 retained the squared-distance ranks `[8,2,3,6,1,7,5]`. Its actual positions and rank intervals give the edge-rank tuples `(3,7,5,6,8,3)` and `(4,7,5,6,8,3)` on sites 3, 5, 10 and 12. The exact Gram sign checker rules out both. The largest factor uses 37 subdivision nodes. The receipt records each factor and all subdivision decisions.

From the repository root, run the following command with Python, SymPy and NumPy. The checker verifies the hashes of W05’s original row file and coordinate program before it rebuilds the geometry.

```sh
python research/math-fleet/workers/w9061612/cp52/verify_word.py
```
