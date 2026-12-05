# Every A087597 input with triangular output index at most 10,000

Let T(n)=n(n+1)/2. The function D(m) reads the unsigned differences between adjacent decimal digits as a decimal integer. It gives zero on a single digit. This census determines all nonnegative integer pairs (n,j) with D(T(n))=T(j) and 0≤j≤10,000, over **every possible input length**.

**Theorem.** There are 59 inputs. Seven have output zero. The other 52 inputs realize exactly 46 distinct positive output indices. The largest input index is **421,647**, with T(n)=88,893,307,128 and D(T(n))=16,037,616=T(5,663). The largest attained output index in the interval is 7,975, attained at input index 28,666. In particular, every qualifying n>421,647 has output index at least 10,001. The [positive pairs](positive-hits.csv) and [zero pairs](ZERO.md) give the whole list.

All 57 outputs T(787),…,T(843) have ordinary decimal preimages. **None has a triangular decimal preimage at any length.** The [separate certificate for those 57 fibers](outputs-787-843.json.gz) covers 1,388 inverse words. The original [digit-walk proof](../../distribution/output-indices/consecutive/RECURRENT_RUNS.md) establishes that this is the unique maximal run of at least 52 consecutive attainable triangular outputs with arbitrary integer preimages.

## Inverting a nonzero output

Fix y=T(j)>0, with L digits. Its first nonzero output digit is the first change from the initial digit in an input decimal word. The input therefore has the unique shape b^h S, where 1≤b≤9 is its leading digit, h≥1 is the initial run length, and S is a word of exactly L digits, including initial zeros within that suffix. Traverse the L edge magnitudes of y from b, moving up or down within 0,…,9. Each successful walk produces one S. If s is its numerical value, the candidate input is

    m = b ((10^h−1)/9) 10^L + s.

The Python program starts at b and generates the suffix left to right. The independent JavaScript verifier starts at the unknown final digit, reconstructs every predecessor right to left, and checks equality of the two complete sets of inverse words. A candidate m is triangular exactly when 8m+1 is a square.

## Cutting off every input length

Write K=h+L for the input length and put E=9(2n+1)²−8b10^K when m=T(n). By the [signed decimal telescoping bound](../../growth/SMALL_VALUES.md), |E|≤U=80y+63. Also E≡1 mod 8. Write K=3v+r, 0≤r≤2, c=b10^r, X=2c10^v and Y=3c(2n+1). Then Y²=X³+c²E with nonzero integral parameter. The absolute value of c²E is at most 810,000U and its second-power radical is at most 4,900U, since rad(c)≤70.

Corollary 7.4 of Rafael von Känel's *Integral points on moduli schemes of elliptic curves*, applied over the ordinary integers, gives the [explicit height bound](../../growth/EFFECTIVE_GROWTH.md)

    h < log(6n+3) ≤ 5x(log x)²,    x = 304,819,200(80y+63).

Indeed m≥10^h for the nonzero-output case, so (6n+3)²=72m+9>e^(2h). To avoid floating-point logarithms, both checkers select an integer k with 8^k>x·3^k and use e>8/3. Each certificate's exponent bound exceeds 5xk² even at its largest j. For j≤1,000 the chosen bound is 10²⁰. [Published height theorem, Corollary 7.4](https://doi.org/10.1112/tlms/tlu003).

## Excluding the long prefixes

The programs check h=1,…,8 by exact integer square roots. For larger h, multiply the discriminant by nine to get

    9(8m+1)=8b10^(h+L)+C,    C=72s−8b10^L+9.

When C is a nonsquare modulo 5⁶, the entire word family is excluded. Otherwise start with the lone residue modulo 1. At a recorded step with old period M and multiplier f, lift every surviving exponent class to all f classes modulo fM. Use only moduli for which the necessary square test has that period. A failed class is impossible for every exponent in it. Keep all remaining classes. The independent replay verifies the period of both 10^h and the repunit modulo each test modulus using affine composition; it constructs the complete set of quadratic residues by squaring integers. Thus it also handles moduli sharing a prime with 9. Each row ends with no classes, or with a modulus greater than the proven height cutoff whose possible representatives below the cutoff were already checked among h≤8.

Across positive j≤10,000 the digit inversion gives **147,417 word families**. The 5-adic test settles 85,080 and the exponent lifts settle 62,337. Of the 10,000 positive triangular targets, 7,486 can be outputs of an unrestricted decimal input, and 46 are outputs of a triangular input. The [zero-output proof](ZERO.md) handles the all-equal word separately and credits the established triangular-repdigit classification.

## Reproduction

Each compressed JSON certificate includes the finite witnesses, periods, moduli and survivor counts. The recurrence deals with exponents far beyond machine integer size. The independent verifier uses BigInt for exponents and exact bounded integer arithmetic for its residue tables. Reproduce the complete census with

```sh
node verify.mjs outputs-1-1000.json.gz outputs-1001-3000.json.gz outputs-3001-5500.json.gz outputs-5501-8000.json.gz outputs-8001-10000.json.gz
node verify.mjs outputs-787-843.json.gz
python3 verify_zero.py | diff - zero-pell.json
```

For example, `python3 certify.py 787 843` regenerates the uncompressed positive-output certificate for the exceptional run. The files concern a bounded range of output indices with unrestricted input length. The A087597 infinitude conjecture remains open.
