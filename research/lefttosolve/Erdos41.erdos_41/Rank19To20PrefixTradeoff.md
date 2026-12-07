# All three rank-19 rows through 15/16 and their rank-20 continuation costs

For a growing row with first term zero, use $D_n=\max_{1\le j\le n} a_j/j^3$. A row is $B_3$ when unordered three-term sums, including repetitions, are unique. The following statements concern an exact seven-term prefix.

| Prescribed first seven | First $D_{19}$ | Smallest twentieth site of its unique row | Second distinct $D_{19}$ | Smallest twentieth site of that unique row |
|---|---:|---:|---:|---:|
| 0, 3, 8, 26, 43, 107, 210 | 267/289 | 10124 | 3813/4096 | 8791 |

The two rows, in increasing price order, are

```
0, 3, 8, 26, 43, 107, 210, 375, 506, 571, 723, 1543, 1833, 2474, 3049, 3750, 4539, 5329, 6169
0, 3, 8, 26, 43, 107, 210, 324, 366, 696, 992, 1479, 2031, 2409, 3086, 3813, 4361, 5201, 6312
```

Thus the first rank-19 optimizer extends with price at least $2531/2000$. The second rank-19 optimizer extends with price at least $8791/8000$, which it attains. For any extension of the prescribed seven terms to rank 20:

1. If $D_{20}<2531/2000$, then $D_{19}\ge3813/4096$.
2. If $D_{20}<8791/8000$, then $D_{19}>15/16$.

The strict bound in the second item follows from the complete inclusive census. The third distinct price also follows directly from the rank price grid. For $1\le j\le19$, the least price with denominator $j^3$ strictly above $3813/4096$ is $(1+\lfloor3813j^3/4096\rfloor)/j^3$. The smallest of these 19 numbers is $3142/3375$, attained at $j=15$. The price $3142/3375$ is attained. The exhaustive branch with eighth site 333 in the inclusive $15/16$ search returned the row below; its fifteenth site is 3142 and its first legal twentieth site is 9960. The price-grid bound and this witness together determine the third distinct price. The complete enumeration found it exactly once, with no further rows at this threshold. All 77 eighth-coordinate subtrees combined visited 165,149,830 native states. In the region $D_{19}\le15/16$, the first and second rows give the only undominated $(D_{19},D_{20})$ pairs; the second has both lower rank-19 price and lower available rank-20 price than the third. [Full branch receipt](receipts/depth19-seven210-frontier-fifteensixteenths.json)

```
0, 3, 8, 26, 43, 107, 210, 333, 426, 778, 1109, 1481, 1802, 2312, 3142, 3760, 4159, 5384, 6328
```

## Exhaustion and replay

The search with the first row explicitly excluded visits 181,597,875 moving-origin signed-ledger states and returns the second price. Its original seven-term threshold has 97 eighth-coordinate branches. See `receipts/depth19-seven210-first-two-prices.json` at `aa63bf724115dcebf3fad990f1bb0f66374099e0`. An independent inclusive enumeration of equality at the first price visits 38,200,261 fixed-origin states, reported at `89506696782e544166ae6e3fa95614811eb54e06`. For equality at the second price, the reduced denominator is $2^{12}$, so $16\mid j$ and the only candidate rank is $j=16$. Its prescribed value is 3813. All 74 possible eighth-site subtrees together visit 25,248,562 states and return exactly the second row. See `receipts/depth19-seven210-second-equality.json` for the per-subtree commands and counts. Both independent enumerations allow repeats of a summand.

To check each twentieth site directly, enumerate the 1,330 old triple sums. For successive integers $x>a_{19}$, test whether the 190 sums $x+a_i+a_j$ with $i\le j$, the 19 sums $2x+a_i$, and $3x$ are all new and mutually distinct. The first successes are 10124 and 8791 and each gives 1,540 unique triples. Running `python3 check_two_price_extensions.py` reproduced both first extensions and the price-grid calculation. Its stdout and source digest are in `receipts/two-price-rank20-extensions.json`. These native strict and equality traversals are specific to this prefix. The unrestricted rank-19 upper from the first row has a separate Lean receipt at `cc3be5c08436771b5af10fac417588aad46eedd2`.

For comparison, prescribing 161 at rank seven gives a different tradeoff. Its unique best rank-19 row costs $6339/6859$ and first extends at 9874, giving $4937/4000$. The same seven terms admit a different rank-20 row of price $1111/1125$; see `DepthTwenty1111Upper.lean`. Thus attaining that rank-20 bound requires leaving the best rank-19 row. 
