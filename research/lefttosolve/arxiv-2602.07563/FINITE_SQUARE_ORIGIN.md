# Nearest zero to the origin for every square board of size 3 through 20

Let $P_k(u)$ be the numerator of recurrence (41) on the $k$-square board,
in the normalized variable $u=z/k$, with standard denominator $D_k(u)$.
For every integer $3\le k\le20$ the entire **closed disk centered at zero**
of radius $1+1/[k(k-2)]$ contains just one zero of $P_k$, a simple real
zero strictly between $1$ and that radius. No other numerator zero has the
same or smaller modulus. For $k=20$ the *physical* zero is
$z=20.040789629754997\ldots$ (exact rational enclosure in the receipt).
This is a finite result for square boards. Only the disk *centered at the
first pole* is certified for every square size by
[ALL_RANK_LOCAL_ZERO.md](ALL_RANK_LOCAL_ZERO.md).

## Exact polynomial and three disk counts

[check_square_origin_counts.py](check_square_origin_counts.py) computes
the polynomial directly by division-free elimination of the original
triangular recurrence, starting from $L_{0,0}=1$. All live entries share
the product of previously encountered pivots as denominator. To solve a
new off-diagonal entry, accumulate its numerator from the other live
entries, then multiply every retained predecessor numerator by the new
pivot $1-ku(i-j)/[i(k-j)]$ to restore their common denominator. The
diagonal has unit pivot. All coefficients are rational, and the final
degree is exactly $k(k-1)/2$. This route does not use any of the
pole-centered Taylor coefficients or global analytic majorants.

For a polynomial $p(w)=a+\cdots+bw^n$ with real coefficients, put
$p^*(w)=w^n p(1/w)$. If $|a|>|b|$, the lower-degree polynomial
$p-(b/a)p^*$ has exactly the same number of interior disk roots.
If $|b|>|a|$, the lower-degree polynomial $(p-(a/b)p^*)/w$ has one
fewer. To justify both steps, induct backwards from a nonzero constant.
A boundary zero of $p$ would also be a boundary zero of $p^*$ and of
the reduced polynomial; by induction there is none. On the circle
$|p^*|=|p|$, and Rouché's theorem gives the claimed count. Strict
comparisons exclude the ambiguous equal-modulus case throughout.

Apply these reductions to $P_k(a+bw)$ at $(a,b)=(0,1)$,
$(0,1+1/[k(k-2)])$ and $(1,1/[k(k-2)])$. The counts are respectively
$0,1,1$ at every size in this range, with zero boundary roots. The strict
sign change between the real poles locates the unique root in the
intersection. Its multiplicity must be one because it accounts for the
whole count.

## Reproduction and independent checks

- [SQUARE_ORIGIN_COUNTS.json](SQUARE_ORIGIN_COUNTS.json): exact primitive-integer Schur reductions on all three disks through $k=12$.
- [check_extended_square_counts.py](check_extended_square_counts.py) and [SQUARE_EXTENDED_COUNTS_3_20.json](SQUARE_EXTENDED_COUNTS_3_20.json): outward rational intervals, through $k=20$ (degree 190). Bounds are rounded out after every operation. Each division checks strict separation from zero. The recorded symbols give every strict Schur decision, and the counts agree with the exact-integer route throughout the overlap.
- [check_original_board_values.py](check_original_board_values.py) and [INDEPENDENT_BOARD_VALUES.json](INDEPENDENT_BOARD_VALUES.json): compare $P_k/D_k$ at five rational arguments per rank with an independently coded backward queue recurrence, then bracket the unique zero by 68 exact sign bisections. At $k=20$ the two physical endpoints are $53234973696260568378353/2656331146614175432704$ and $106469947392521136756707/5312662293228350865408$.

Run from this directory with Python 3:

    python check_square_origin_counts.py 12
    python check_extended_square_counts.py 3 20
    python check_original_board_values.py

These are mathematical calculation certificates; they are not an official
Lean verdict on the unrestricted assignment problem.
