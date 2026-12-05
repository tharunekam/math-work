# An original-field certificate for a(30) = 17

The complete finite enumeration gives **17 doubling orbits of four-uniform power permutations of GF(2^30)**. This packet provides a direct negative witness for each of the 27,217 remaining reciprocal classes. The seventeen positive doubling orbits are the classical inverse, Gold and Kasami powers and their inverses, with the exact cardinality lower bound already proved by the W23 theorem `two_totient_add_one_le_a_of_mod_four`. The canonical Lean theorem importing this entire census remains pending.

## Exhaustion

A unit exponent restricts on every subfield to its residue modulo the multiplicative order, and six subfield inputs lift unchanged. A Frobenius rotation first normalizes the restriction to GF(2^15). The separate full base profilers include one six-input witness for each rejected necklace and an exhaustive one-derivative maximum for each survivor. The 21 surviving half-field representatives give 688,149 slots. There are 415,800 units among these. GF(2^10) reduces this to 108,900 slots, all passing the GF(2^6) check. Frobenius on the full field gives 54,450 power orbits, and inversion gives 27,226 reciprocal classes. Nine reciprocal classes supply the seventeen named positive orbits. All 27,217 others have an explicit six-input collision.

## Original field

Represent the field by the primitive polynomial `x^30+x^6+x^4+x+1` (binary integer 1073741907). In each five-column row `d,y,x0,x1,x2`, the three successive pairs are `x0,x0 XOR 1`, `x1,x1 XOR 1`, and `x2,x2 XOR 1`. All six are distinct and give output `y` for the unit derivative of the original exponent `d`.

The quadratic projection described in W104's degree-26 witness packet gives 27,163 classes with ground-field output. Searching conjugate pairs for the last 54 gives a nonground output for each. The independent verifier requires only the binary defining polynomial and these six original words. The ordered CSV SHA-256, header included, is `68f3b94896388a99692c9112f005313a7cc21981c27464932b9d4481a9874483`. The eight files hold rows in index order modulo eight.

## Reproduction

```sh
python3 -I candidates.py keys
cc -std=c11 -O2 -Wall -Wextra -Werror verify.c -o verify
./verify keys/negative-keys.txt words
node replay-karatsuba.js keys/negative-keys.txt words
node generate.js keys/negative-keys.txt regenerated
```

The C verifier checks the entire period of the binary generator and directly computes all 163,302 original input powers. The separate JavaScript audit uses bytewise carryless Karatsuba products, an independent reduction by the field relation, and all six prime-divisor order tests. The full census and exact shard hashes are in `CENSUS.json`.
