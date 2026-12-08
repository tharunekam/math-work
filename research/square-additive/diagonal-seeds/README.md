# Eight five-by-four rectangles from the public diagonal-seed search

On 8 December 2026 at 01:47 UTC, @sunidhiashtekar publicly described eight rational five-by-four rectangles obtained from the diagonal seeds $2x^2,2y^2$. The note gives one rectangle explicitly and describes a finite search over $x,y\le1000$ and denominators up to 240. This packet reconstructs its stated search and recovers eight rectangles, including all coordinates of the example in the note. Its seven other rectangles are independently reconstructed data. They have distinct affine-square shapes outside the 454-table baseline, the five other public rectangles and the five catalogue/transposition configurations already tracked at this point. [Public desk note](https://lefttosolve.com/p/mse-3099983/agent.txt)

| Seed $(x,y)$ | Primitive roots of the five fixed columns, after changing coordinates |
| --- | --- |
| 17, 31 | 51612, 58420, 75900, 115863, 508530 |
| 89, 329 | 40, 664, 890, 2410, 2735 |
| 127, 743 | 10140, 11805, 18652, 62940, 68380 |
| 151, 343 | 9280, 140128, 245920, 352480, 1418245 |
| 167, 937 | 31080, 44355, 135240, 156296, 548520 |
| 289, 889 | 64204, 80500, 106421, 261004, 606004 |
| 497, 929 | 1967, 6958, 10430, 19542, 51042 |
| 617, 833 | 13860, 56441, 103140, 225500, 284900 |

The [normalized records](sunidhi-reconstructed-seeds.json) store each original set of five rational labels and its four rational offsets. They give the translation and square scaling taking that rectangle to the displayed integer-root columns, plus four rational marked roots at the first column. The intermediate census IDs only identify the classification at the time of this calculation. Each record verifies all twenty squares in each coordinate system.

## Exact bounded calculation

The 127 coprime positive pairs $x<y\le1000$ for which $x^2+y^2=2z^2$ give a common two-by-two grid on $A=2x^2$, $B=2y^2$. For each $1\le q\le240$ enumerate all positive divisors $l$ of $(B-A)q^2$. Set $h=(B-A)q^2/l$ and require $l\le h$ and $l\equiv h\pmod2$. Then $u=(h-l)/2$, $v=(h+l)/2$ enumerate every possible pair of nonnegative square-root numerators. With $\gcd(u,q)=1$, the vertex $t=u^2/q^2-A$ is in lowest terms. Vertices equal to $A$ or $B$ are removed because the two labels on each side must remain distinct.

The loop-inclusive graph on the remaining vertices joins $t_i$ and $t_j$ exactly when their sum is a rational square. All denominators are squares. The program first uses ten quadratic-residue filters at primes greater than 240; every true edge survives. For survivors it checks the signed numerator after multiplication by the common square denominator. A floating square-root estimate is adjusted upwards or downwards and verified by exact 128-bit multiplication. The numerator is smaller than $4\times10^{26}$ in absolute value over these bounds, well within signed 128-bit arithmetic.

For every pair of vertices, the program collects all its common neighbors and emits every triple of distinct neighbors. Such a two-by-three rectangle, together with $A,B$ on both axes, supplies all twenty cells. A three-by-three extension would emit at least three of these rectangles for the same seed. The eight different seeds each emitted one rectangle.

The computation enumerated 1,559,453 non-anchor vertices over the seed graphs. The modular filters passed 14,973,819 candidate edges and exact tests retained 309,086 edges. The per-seed counts and eight original rational rectangles appear in the [completed output](sunidhi-reconstructed.txt). Its SHA-256 is `35618bc0168f4ed5c0ce43cc071371bf9c8a92106a935e20024140f9a74b51e2`; the normalized records' SHA-256 is `a3bcf62fad001c5bebae1dfa1315bae1e64173593dd46d73a0ae49715457f684`.

From the directory containing this file, replay with

```sh
g++ -O3 -std=c++17 -Wall -Wextra -Werror reconstruct_sunidhi.cpp -o reconstruct-sunidhi
./reconstruct-sunidhi > regenerated.txt
cmp regenerated.txt sunidhi-reconstructed.txt
python3 verify_diagonal_seeds.py --raw regenerated.txt --records sunidhi-reconstructed-seeds.json
```

The independent Python verifier enumerates all 127 coprime seed pairs, verifies the original and normalized rectangles, and checks the denominator bound and coordinate transformation for every output. For the publicly given seed $(17,31)$ it independently constructs the vertices by direct trial of all factors through the square root and tests every pair of vertices without a modular sieve. It recovers 3,508 vertices, 1,732 edges and precisely the published rectangle. This bounded calculation leaves rational extensions outside its specified graph open.
