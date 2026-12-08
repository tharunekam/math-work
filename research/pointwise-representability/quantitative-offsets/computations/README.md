# Least restricted offsets in explicit represented integers

An offset is the sum of the two restricted squares. On inputs congruent to 7 modulo 8, the only possible dyadic coefficient pairs for this sum are (1,1), (4,1), and (1,4). Indeed, a restricted square has residue 0, 1, or 4, and the residual must have residue 0, 1, 2, 4, or 5. The offsets to consider are therefore exactly the three shapes applied to powers of 9 and 25. The certificates count distinct smaller offsets, including collisions between shapes only once.

For example, 71 = 10 + 5² + 6², with 10 = 9 + 1. The two smaller candidate offsets are 2 and 5. The residuals 69 and 66 each have 3-adic valuation one. Hence 10 is the least successful restricted offset for 71.

## Finite certificates

Each row uses T = 9ᵈ + 4·25ᵈ. The JSON contains both norm coordinates in hexadecimal and the complete list of distinct blocking primes. The input is n = T + x² + y².

| Certificate | d | Smaller offsets | Blocking primes | Largest prime | Decimal digits of n |
| --- | ---: | ---: | ---: | ---: | ---: |
| guaranteed-t4.json | 4 | 96 | 96 | 1,319 | 528 |
| t8.json | 8 | 336 | 30 | 367 | 117 |
| t20.json | 20 | 1,879 | 96 | 1,327 | 491 |
| t46.json | 46 | 9,657 | 366 | 5,527 | 2,379 |

Run the following commands in this directory with Python 3.9 or later and assertions enabled.

```sh
python generate.py 2 4 4 --distinct > guaranteed-t4.json
python generate.py 2 8 8 > t8.json
python generate.py 2 20 20 > t20.json
python generate.py 2 46 46 > t46.json
python verify.py guaranteed-t4.json t8.json t20.json t46.json
```

The verifier independently enumerates the restricted squares, tests parity, verifies primality by trial division, and checks that each smaller residual has exact valuation one at a listed prime congruent to 3 modulo 4. Such a residual cannot be a sum of two squares. Replacing x by x+2P²j for any nonnegative integer j, where P is the product of the listed primes, preserves every blocking congruence as well as the parity. Each row thus gives an unbounded family. In these families the least successful offset is fixed. The universal problem asks instead for a representation of every input.

## Guaranteed bound with separate primes

Write m for the number of distinct primitive offsets below T. For each such S choose a different prime p ≡ 3 (mod 4) such that p > m and p does not divide T−S. These choices exist since infinitely many primes are 3 modulo 4 and only finitely many divide each positive difference. Write P for their product, using 1 for the empty product.

Over the field with p elements, every nonzero c has a representation x²+y²=c with x nonzero. The sets of squares and of c minus squares each have size (p+1)/2 and hence intersect. If a resulting pair has x=0, exchange its coordinates. Use this fact with c=S−T. Combine the chosen coordinates prime by prime with CRT and require x odd; use y odd when T≡5 (mod 8), and y≡2 (mod 4) when T≡2 (mod 8). The centered representatives obey |x|≤P and |y|≤2P.

Set n(k)=T+(x+2Pk)²+y². For each assigned p, (n(k)−S)/p modulo p is affine in k with nonzero coefficient 4x(P/p). Consequently that prime excludes at most one choice of k in {0,…,m}. At most m forbidden choices leave a usable lift. This yields the uniform bound

```text
n ≤ T + (P+2Pm)² + 4P² ≤ T + 2(8P(m+1))².
```

The algorithm's distinct-prime mode checks this construction directly. The default mode chooses residue classes that cover several smaller offsets at once. If T and S have the same residue modulo p, it can still block S whenever S and T differ modulo p² by choosing both norm coordinates zero modulo p. For other classes, a nonzero first coordinate again gives a freely adjustable lift. It greedily tries small simultaneous lifts, then fixes heavily constrained prime residues one at a time. Every such class has at least one permitted lift by construction. The certificate verifier needs none of the search heuristics.
