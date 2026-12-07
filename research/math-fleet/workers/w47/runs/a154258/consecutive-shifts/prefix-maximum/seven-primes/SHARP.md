# The unique longest block covered by seven odd primes

For S={F_s+F_t² : s,t≥2 and at least one of the two Fibonacci values is odd}, the largest consecutive block in a union of seven odd-prime translates p+S has length **127**. The only such block and the only set of seven primes attaining it are

    [7,133] and {5,11,17,47,53,59,83}.

Among blocks with even first input the maximum is **126**, attained on [8,133]. In comparison the common-parity integer translates in the previous checkpoint can cover 131 sites. The obstruction to realizing those longer covers with primes can already be seen modulo 3 and 5.

| Width | Anchor parity | Number of maximal-mask covers | Possible actual anchor tuples | Prime realizations |
|---:|---|---:|---:|---:|
| 128 | even | 9 | 9 | 0 |
| 128 | odd | 4 | 4 | 0 |
| 127 | even | 16 | 16 | 1 |
| 127 | odd | 9 | 9 | 0 |

For a block starting at n, each prime p has anchor a=n−p, so anchor and start parities are opposite. The finite-window reduction (../ALL-WINDOW-PATTERNS.md) supplies a same-parity containing maximal mask for each occupied prime window. The enumeration exhausts all covers by up to seven maximal masks of the finite rectangle; six translates cannot cover these widths (the bound for six is 106). For each of the seven masks in a cover, take the offset positions absent from the union of the other six. Every corresponding actual prime window must contain these exclusive positions.

For each exclusive set P, the checker enumerates all translates of P into each of three sets. These are the distinct shifts from the 32-by-16 rectangle, the 15 Fibonacci squares at indices 2 through 16, and {0,F_2,…,F_14}. The geometry in PROOF.md explains why these three tests suffice. Every exclusive set has at least two sites. Each test against the last two sets fails, hence only the original rectangle anchors remain possible. After the parity check each slot has one possible anchor except four width-127 even-anchor slot lists with two choices. Test the Cartesian products, discard those failing to cover the full window, and remove duplicate anchor tuples. All the remaining anchor windows lie in the exact small range where rectangle membership agrees with S: their largest queried shift is less than 192, while F_33 and F_17² both exceed 192.

For every surviving anchor tuple A, there is q=3 or 5 such that A exhausts the residues modulo q. If each n−a is an odd prime, at least one equals q. All candidates n therefore belong to {a+q : a∈A}. Exact trial division on these finite candidate tuples gives the table. The sole survivor has A={−76,−52,−46,−40,−10,−4,2}, n=7, q=5. Every prime in the displayed seven-prime set is used. The positive witnesses for all 127 inputs are in prime-block-127.json.

Run `node enumerate_winning_covers.mjs W E` with W=127 or 128 and E=0 or 1, then pass the four resulting JSON files to `python classify_prime_covers.py <files...>`. The theorem is a computer-assisted upper bound, paired with explicit positive witnesses. It is a supporting theorem for A154258.
