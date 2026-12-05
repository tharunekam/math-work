# A density theorem for two unequal digit changes

Suppose a primitive nonconstant decimal word of width `w` has two cyclic changes of one sign, with distinct sizes `a,b∈{1,…,9}`. Require the input and cyclic-difference fractions to have square reduced denominators, as they must in the registered H2 construction. Sixteen of the 36 unordered unequal pairs are impossible at every width and every separation. They comprise **all 15 pairs from `{1,2,4,5,8,9}`, together with `{3,6}`**.

The same obstruction rules out *every* unequal pair on a set of positive integers of natural density **31/768**. At those widths, every qualifying nonconstant word must have at least three rises and at least three falls. This is a density in the set of all possible widths. It includes every integer **`w≡45 mod 54`**. At widths `w≡2 mod 3`, one of two unequal jumps must have size seven.

## Jacobi condition

Set `Q=10ʷ−1`, `s=sf(Q)`, `g=gcd(a,b)`, `A=a/g`, `B=b/g`, and `t=s/gcd(s,g)`. If the positions have cyclic separation `j`, their sign sum implies `t|A+B10ʲ`. Consequently `gcd(AB,t)=1`. Moreover `(−AB/t)=(10/t)ʲ`, using Jacobi notation and the invertibility of `B`. [Signed-jump divisibility](../cyclic-turns/RESULT.md)

For `w≥3`, write `Q=s z²`. The square `z²` is one modulo eight and is a nonzero square modulo five. Thus `s≡7 mod 8`, `s≡±1 mod 5`. Quadratic reciprocity gives `(−1/s)=−1`, `(2/s)=(5/s)=(10/s)=+1`. For two distinct decimal sizes the only prime of `s` which can divide their gcd is three, and `(10/3)=1`. Hence `(10/t)=1`. The **separation-independent necessary condition is `(−AB/t)=1`**, including the unit test since a Jacobi symbol is zero when the numerator and denominator are not coprime. The small widths are already excluded. [Jacobi reciprocity and supplementary laws, NIST DLMF §27.9](https://dlmf.nist.gov/27.9) · [Square-denominator screen](https://github.com/tharunekam/math-work/blob/9cbf9234b026d01f367e165faf1e71456b1a5b1c/research/math-fleet/workers/w125/h2-no-lift/SQUARE_DENOMINATORS.md)

For distinct sizes in `{1,2,4,5,8,9}` the gcd is prime to `s`. All six sizes have symbol +1 when units, so their negative product has symbol −1. If either size fails to be a unit, the pair is already impossible. For `{3,6}` the reduced negative product is −2. It has symbol −1 modulo `s`; removing three, if necessary, preserves this value because `(−2/3)=1`.

## Determining the characters without factoring the repunit

Write `e=v₃(w)` and `u=w/3ᵉ`. Then `v₃(Q)=e+2`, and the residue of `Q/3^(e+2)` modulo three is `u mod 3`. Indeed expansion of `(1+9)ᵘ−1` gives the initial valuation and unit. Each subsequent cubing contributes one additional factor three, with unit one modulo three. Thus three occurs in `s` just when `e` is odd, and the quadratic character of the unit part of `s` at three is `(u/3)`.

If `6∤w`, seven does not divide `Q`, and `(s/7)=((3ʷ−1)/7)`. If `6|w`, put `f=v₇(w)` and `v=(w/6)/7ᶠ`. We have `v₇(Q)=f+1` and `Q/7^(f+1)≡v mod 7`, since `(10⁶−1)/7≡1 mod 7`. The binomial expansion gives the same unit-preserving lifting calculation as at three. Thus seven occurs in `s` just when `f` is even in this case. Removing a square factor does not change a nonzero local quadratic character.

These data completely determine the Jacobi symbol above by multiplicativity and reciprocity. Removing three from the modulus flips the characters of −1, two and five and leaves their product at ten fixed. It also flips the unit's character at seven since `(3/7)=−1`. In particular at `w≡2 mod 3` the characters of three and six modulo `s` are +1, whereas seven has character −1. All small primes are units in this case. Hence the size seven must occur.

## Counting the widths

The accompanying exact rational enumeration uses the probabilities `2/3,1/4,1/12` for `e=0,e odd,e positive even`. The unit `u mod 3` is equally likely to be one or two. When `6|w`, the probabilities of `f` even and odd are `7/8,1/8`, and the unit `v` has each character modulo seven with probability one half. Parity, the 3-adic conditions and the 7-adic conditions are independent by the Chinese remainder theorem at each fixed pair of valuations. Geometric tails tend to zero, so summing the residue-class densities gives natural densities.

| Number of unequal pairs surviving this necessary condition | 0 | 1 | 6 | 8 | 12 | 14 | 18 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Natural density | 31/768 | 31/128 | 1/128 | 257/768 | 7/384 | 145/768 | 43/256 |

The zero column can also be seen directly. Require `e` positive even and `u≡2 mod 3`, which has density `1/24`. The character of three is then +1.

* At odd widths in this class, `w≡3 mod 6`. The residue `3ʷ−1≡5 mod 7` is a nonresidue, so reciprocity gives `(7/s)=+1`. All nine sizes now have character +1 modulo `s`.
* At even widths in the class, either seven divides `s` (density `7/8` conditional on the other data), or seven is a unit with character +1 (conditional density `1/16`). In the first case an unequal pair involving seven fails the unit test. Every remaining size has character +1.

This gives `(1/24)·(1/2)·(1+15/16)=31/768`. The previous equal-progression theorem excludes equal pairs at every width, and a single change of either sign is also impossible. [Equal changes](../cyclic-turns/EQUAL_PROGRESSION.md)

In the one-pair column the unique surviving pair is either `{3,9}` or `{6,9}`, each on a set of density `31/256`. Suppose a registered H2 word at one of those widths had exactly two rises and exactly two falls. Every change would be divisible by three and the jump of nine would visit both zero and nine, so all its digits would lie in `{0,3,6,9}`. That entire alphabet is excluded by the independent forced-rotation theorem. Thus, over the union of the zero- and one-pair columns, of density **217/768**, every registered upper word must have at least five nonzero cyclic changes. This last step uses the H2 coefficient conditions in the forced-rotation theorem. [Forced four-digit alphabets](../upper-word-graph/SQUARE_RESIDUES.md)

## A forced rotation when both signs have the same two sizes

More generally, suppose the rises and falls both have the same two unequal sizes `a,b`. Label the two rising positions `i,j` by the sizes `a,b`, and label the falling positions `k,l` in the same order. Then **`j−i≡l−k mod w`**. Equivalently, the two labeled falling positions are a single cyclic translate of the two labeled rising positions.

Indeed `s` divides both `a10ⁱ+b10ʲ` and `a10ᵏ+b10ˡ`. With the reduced modulus `t=s/gcd(s,gcd(a,b))` the two reduced coefficients are units. Solving both congruences for the same ratio of unit coefficients gives `10^(j−i)≡10^(l−k) mod t`, where cyclic exponents may be interpreted in the group of units. Only the prime three can have been removed from `s`. Since ten has order one modulo three and order `w` modulo `s`, its order modulo `t` is still `w`. [Full-order theorem](../cyclic-turns/FULL_ORDER.md)

In particular, at every width `w≡2 mod 3`, if there are exactly two rises and two falls then both pairs include seven. Their total amplitudes are equal because the signed changes telescope around the cycle, so their other magnitudes coincide as well. The rotation conclusion therefore applies at every such width, a set of density one third.

Run `python3 -I replay.py` to recover the table, the 16 universal omissions and every underlying state. An independent Euclidean Jacobi implementation confirmed all 13,464 width–pair comparisons on the 374 certified widths from 3 through 376. To replay that check from this directory, run `python3 -I crosscheck.py ../../../h2-screen/lucas100.json ../periods101-200/certificates.json ../periods201-376/factors.json`. Passing the necessary test alone does not construct a word.
