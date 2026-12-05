# Infinitely many triangular outputs with decimal preimages but no triangular preimage

Write T(j)=j(j+1)/2 and let D(m) concatenate the unsigned differences of adjacent decimal digits. This result gives quantitative families of triangular numbers T(j) that can be obtained as D(m) but can never be obtained as D(T(n)).

**Theorem.** The three-digit suffixes `916`, `920`, `925`, `970`, `975`, `986` occur among triangular numbers and are valid adjacent-difference words. None can end the difference word of a triangular input. They are the complete list of such obstructions detected by looking at the last four input digits and the last three digits of a triangular output. They give exactly 24 residue classes of j modulo 2,000. In **each** class at least exp(c√log X) different indices j≤X, for a fixed c>0 and all sufficiently large X, give a physically attainable T(j). Every one of these physically attainable outputs lacks a triangular preimage at every input length.

## The six suffixes

| Output suffix | Possible last four input digits | Classes of j modulo 2000 |
|---|---|---|
| 916 | 0982, 9017 | 88, 536, 1463, 1911 |
| 920 | 0977, 9022 | 240, 384, 1615, 1759 |
| 925 | 0972, 9027 | 649, 774, 1225, 1350 |
| 970 | 0922, 9077 | 340, 715, 1284, 1659 |
| 975 | 0927, 9072 | 325, 549, 1450, 1674 |
| 986 | 0917, 9082 | 708, 916, 1083, 1291 |

Each candidate input ends in 2 or 7, hence is 2 modulo 5. Triangular residues modulo 5 are 0, 1 and 3. Any input producing one of these suffixes has at least four digits, so a leading zero within the last four places causes no exception. For completeness of the local table, the verifier enumerates all four-digit strings, T(n) modulo 10,000 for n modulo 20,000, and T(j) modulo 1,000 for j modulo 2,000.

## An explicit family in each residue class

For each residue choose the seed integer b and the scale g in [the exact table](seeds.json), where b lies in the required residue class. Let S be the sum of distinct powers 10^e. The exponents are sufficiently large and spaced as below. Put j=b+gS. When g=2,

    T(j)=2S²+(2b+1)S+T(b).

Its low digits consist of T(b), separated by zeros from copies of the coefficient word C=2b+1. Above those are single digits 2 (at the doubled exponents) and 4 (at sums of distinct exponents). One residue class, 384, uses b=14,384 and g=1. Then

    T(j)=S²/2+(2b+1)S/2+T(b).

The coefficient blocks C=10b+5 now start at places e−1. The higher digits are 5 at places 2e−1 and 1 at places e+f, e≠f counted as unordered pairs.

A decimal output is attainable exactly when its digits can be traversed as distances on the digit set {0,…,9}. One can read from right to left, since each edge is undirected. The verifier starts with all ten possible terminal digits and reads T(b) backwards; then it repeatedly reads C backwards. The table records the exact sets reached up to the first repeated nonempty set, encoding digit v by bit 2^v. For every seed the state returns to a nonempty earlier state. Thus any number of coefficient blocks works. Zeros preserve states. All remaining high digits are at most 5, and from any current digit one can always take any step of magnitude at most 5. A leading zero in the resulting input can be replaced by a leading 9 by reflecting every digit d to 9−d. Thus every constructed output has a positive canonical decimal preimage.

## Counting without carries

Use the Erdős–Turán Sidon construction also used in [W109's unrestricted-output lower bound](https://github.com/tharunekam/math-work/blob/6409cbd5198da6b55915efc5a964dddcf1741651/research/math-fleet/workers/w109/runs/a087597/digit-language/OUTPUT_INDICES.md). For an odd prime p set

    e_i=16(2p²+2pi+(i² mod p)),      0≤i<p.

All unordered pair sums, including diagonal pairs, are distinct. Equality of two sums first fixes i+j as an integer, by division with remainder by 2p before the scaling and shift. Reduction modulo p gives the same i²+j²; the sum and product then determine the same unordered pair in the field. The exponents and their pair sums are multiples of 16. Every exponent is between 32p² and 64p²−16p−16. Consequently all high square terms lie strictly above, and are separated from, the coefficient blocks, whose widths are at most six. Offsetting a place by one in the g=1 formula preserves the required separations. T(b) fits below the first block. The formulas therefore describe ordinary base-ten digits without carries.

Each nonempty subset of the p exponents gives a distinct j<10^(64p²) and leaves j≡b modulo 2,000. Taking p between half of floor(√(log10 X)/8) and that bound by Bertrand's postulate yields at least 2^p−1≥exp(c√log X) constructed indices for all sufficiently large X, after decreasing c if needed. The Sidon estimate concerns the number of explicitly constructed outputs with ordinary preimages. The six terminal obstructions exclude all triangular preimages for them.

`python3 verify.py` regenerates the finite receipt, including independent positive controls on every nonempty subset of a five-element Sidon set for each of the 24 classes (744 exact large-integer checks). Infinite coverage follows from the finite state cycles and the Sidon argument. This construction gives no new element of A087597.
