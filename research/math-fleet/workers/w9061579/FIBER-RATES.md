# Decimal block multiplicities and the uniform shift estimate

In the [joint digit-block count](PAIR-DENSITY.md), fix the preceding digit, an input residue and an edge-output residue, both modulo 5^w. Let B_w be the largest number of w-digit words attaining such a triple, including words padded with zeros. Exact enumeration gives the following maxima.

| Width w | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | --- | --- | --- | --- | --- | --- |
| B_w | 5 | 5 | 6 | 7 | 8 | 8 |

For each preceding digit d=0,…,4 the programs enumerate every residue a and every lift a+j·5^w<10^w, and form a histogram of its output residues. Complementing all digits sends d to 9−d, permutes the input residues and preserves every edge. This proves exhaustiveness for the other five preceding digits. The raw tables give width, preceding digit, observed maximum and a pair of residues attaining it. [Widths 3–7 program](blocks/fiber_widths.cpp) and [table](blocks/widths3-7.csv). [Width 8 program](blocks/width8.cpp) and [table](blocks/width8.csv). The width-three cap has a [separate Lean proof](blocks/A087597Sharp.lean). For widths four through eight these certificates come from ordinary finite enumeration.

To reproduce, compile each C++ file with a C++17 compiler using -O3. Run the first executable with argument 7 and the second with no arguments. Compare the complete outputs with the two CSVs.

The eight-digit bound replaces the jointly critical factor in the two-valuation shell sum of [the uniform shifted local theorem](SHIFTED-RESIDUES.md) by b=8^(1/8)/2. The two one-sided factors remain d=1/√5 and e=3√5/10. Here d<b<e<1. For max(i,j)=t, the i≥j half sums to O(b^t) by summing powers of d/b. The j≥i half sums to O(e^t) by summing powers of b/e. The less than eight leftover digits affect only the fixed constant. The uniform local-factor truncation error and modulus of continuity therefore improve to O((3√5/10)^k), simultaneously for all translations in the 5-adic integers. The corresponding Hölder exponent is log(10/(3√5))/log(5).
