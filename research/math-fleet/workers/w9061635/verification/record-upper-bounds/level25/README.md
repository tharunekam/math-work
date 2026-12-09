# Wilson's comparison at index 24

Let `a n` be the first positive integer `m` for which `m(m+1)` has at least `n` distinct prime factors. Let `base n` be the first base `b ≥ 2` for which `b` and `b-1` together have exactly `n` distinct prime factors. The registered definitions are `OMA.S_oeis_a059958.a` and `OMA.S_oeis_a059958.base`. The OEIS gives the threshold sequence through the 23rd entry, 567,969,628,457,303,709, credited to Bill McEachen. [OEIS A059958](https://oeis.org/A059958) · [Registered statement](https://github.com/lefttosolve2/open-math-agents/blob/d6a95d9db605f422997542f66ec56621c49622c6/statements/oeis-a059958.lean)

## Why the 24th index can be settled without finding its exact integer value

Write `U = 11633946302454493380`. The integer U has the 13 distinct prime factors 2, 3, 5, 11, 17, 29, 37, 43, 61, 79, 97, 131 and 367. The exponent of 2 is two, and all the other exponents are one. Its successor has the 11 distinct prime factors 7, 13, 19, 23, 31, 41, 53, 59, 139, 157 and 3373, each of exponent one. Thus the first crossing of level 24 occurs at or before U.

A first crossing could overshoot only if some positive m through U had at least 25 distinct prime factors in m(m+1). Pick 25 such primes and let P be their product. The other 24 primes in that selection have product at least the first 24 primes' product, 23768741896345550770650537601358310. Every selected prime is therefore at most 5694, since P ≤ U(U+1). This leaves 750 prime choices. Once P is fixed, write m(m+1)=qP, so 1 ≤ q ≤ U(U+1)/P and 4qP+1=(2m+1)².

The independent integer computation covers 172,034,542 supporting prime sets and 206,145,096 candidate multiples. The largest multiplier is 58. Of the candidates, 5,769,539 passed the square filters and needed an exact integer square root. None was a square. Consequently the first crossing of 24 has exactly 24 factors. The registered lemma `Record23.eq_iff_exact 24` then yields `a 24 = base 24 - 1`. The argument also puts the next threshold strictly above U.

The 25-factor upper witness is 63,802,619,805,897,502,530. Both it and its successor are squarefree. Their factorizations in [witnesses.json](../witnesses.json) give the upper bound for the next threshold. These conclusions concern the specified finite indices. The universal Wilson equality and the exact values of the 24th and 25th threshold remain open in this work.

## Independent verification and kernel proof

`node search_25_supports.cjs 11633946302454493380` enumerates the finite support search in a JavaScript runtime with exact big integers. The 128 inclusion patterns for the first seven primes are disjoint. Optional integer arguments select the first pattern and number of patterns. The six square-residue filters discard candidates only when a genuine square is impossible modulo one of their moduli. Remaining candidates receive an exact Newton integer square-root check. [Program](../search_25_supports.cjs) · [Complete arithmetic receipt](../search-25-supports.json)

The Lean certifier independently constructs the choose-or-skip proof tree. A terminal node evaluates the definitional numerical test with `decide +kernel`. Every interior node uses the proved two-branch lemma. The pruning proof follows the registered argument credited to @anywheredoor. The 91 outer subtrees are partitioned into 12 groups, each covering between 17.1 and 17.3 million candidate multiples. Counts and the final tree shape aid reproducibility. A wrong count or malformed branch cannot establish the final proposition, since the Lean kernel checks every subtree's exact parameters and assembled type. [Outer partition](frontier.json) · [Native checker](verify_lanes.py) · [Canonical implication](../Level25Canonical.lean)

The numerical exhaustion above has completed independently. The full level-25 Lean run and its unconditional `#print axioms` receipt are additional verification steps. The earlier released 23rd-index certificate uses a separate search and separate source files.
