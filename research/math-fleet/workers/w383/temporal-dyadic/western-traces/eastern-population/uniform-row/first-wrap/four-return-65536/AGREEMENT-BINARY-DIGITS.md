# Which binary digits distinguish first-wrap agreements

Write a positive even circumference as $2m$. Among genuine singleton line/ring first-wrap agreements, **sixteen specified digits of $m$ determine its entire residue modulo $2^{58}$**. Thus each assignment of the sixteen digits within an aligned block of $2^{58}$ half-sizes gives a menu of $2^{42}$ circumferences with at most one agreement.

| Digits fixed, numbered from zero | Role |
|---|---|
| 2, 34, 35, 36, 37, 38 | Distinguish all 28 allowed half-sizes modulo $2^{40}$ |
| 41, 43, 44, 45, 47, 48, 50, 51, 52, 54 | The ten higher digits outside the eight published odd-record exponents |

An alternative first row is 2, 34, 36, 37, 38, 39. All positive agreements lie in the rank-40 screen, including the short case at circumference 8. Once the lower forty digits agree, consider the first differing higher digit below 58. Each of the eight complementary higher positions is the exponent of an odd right-front record. Two actual agreements cannot first differ at any such digit because the corresponding sampled cell complements. This proves the asserted uniqueness across all aligned blocks at once. It does not specify which sixteen-digit words occur.

## Menus with arbitrarily chosen odd multipliers

The 378 unordered pairs of distinct rank-40 residues have the following half-size difference valuations.

| Valuation | Number of pairs |
|---:|---:|
| 2 | 180 |
| 21 | 32 |
| 23 | 28 |
| 34 | 64 |
| 35 | 32 |
| 36 | 12 |
| 37 | 16 |
| 38 | 14 |

Combining the table with the eight higher odd records excludes forty valuations among 0 through 57. The only eighteen possible valuations in this range are 2, 21, 23, 34, 35, 36, 37, 38, 41, 43, 44, 45, 47, 48, 50, 51, 52, 54.

For each of the other forty valuations $r$, take any positive half-size increment $2^r u_r$ with $u_r$ odd. At any fixed positive starting half-size, the resulting $2^{40}$ subset sums give **1,099,511,627,776 distinct circumferences with at most one agreement**. In the difference of any two labeled corners, the least differing side has a valuation distinct from all the other differing sides, so that valuation persists in the sum. This version uses freely chosen odd multipliers at every coordinate. The sixteen-digit test in the opening table uses ordinary binary digits.

## Signed sums on these menus

Give a black center the value $+1$ and a white center $-1$, for both the line and the ring. On either type of menu described above, the line and ring contributions cancel at every non-agreement. Consequently the absolute value of their **combined signed sum is at most 2** over the entire menu, including after restricting to any subset. With arbitrary real coefficients $w_n$ on the menu, the corresponding bound is $2\max_n|w_n|$. This is an unconditional cancellation estimate at the specified sample times.

The short genuine agreement at half-size 4 also passes every later record test used here. Starting the physical right-front row at 1 and applying $x\mapsto x\mathbin{\mathrm{xor}}((2x)\mathbin{\mathrm{or}}(4x))$, its sampled bits at positions 91, 93, 103, 111, 119, 127, 133, 135, 137 are all zero at times 49, 50, 55, 59, 63, 67, 70, 71, 72 respectively. This direct calculation handles records whose sampled sites lie past the short ring's own first-wrap test.

## Why six linear measurements are needed at rank 40

Exactly ten different nonconstant binary column patterns occur on the 28 screened residues. Their first representatives are 2, 21, 23, 25, 34, 35, 36, 37, 38 and 39. An exhaustive test of their coordinate subsets finds the two six-digit sets above, and no smaller distinguishing set.

Even allowing arbitrary parity checks of all forty binary digits, **five checks cannot distinguish the 28 finite phases**. Divide the ten representative columns into the first four and the last six. The four-bit part takes integer values 0, 1, 11 and 13 in little-endian order, splitting the rows into classes of sizes 10, 14, 2 and 2. A five-output binary linear map on the six remaining coordinates must have rank at least four to distinguish one class of size fourteen. The kernel has dimension one or two. There are 63 plus 651 such subspaces.

For each kernel the checker tests whether the quotient map is injective within every one of the four classes. Exactly eleven survive. Changes of output basis identify the image with a coordinate subspace of the five-bit output. The four projected classes would then need pairwise disjoint translates in the 32-element output group. The first translate can be fixed, and the program tests every choice for the other three. None of the eleven kernels permits these translates. A constant offset on the output does not affect injectivity. This optimality assertion concerns the complete finite rank-40 screen.

Use the archived rank-40 input and run `node rank40-digits.js rank40-independent.json`. The output in rank40-digits.json includes every nonconstant column pattern, every forbidden valuation, and the finite kernel counts. The earlier record data and physical startup comparisons are documented in RANK-40.md and AGREEMENT-PROGRESSIONS.md.
