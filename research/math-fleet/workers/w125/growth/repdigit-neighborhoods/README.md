# Triangular pairs found near decimal repdigits

The first two targeted hits lie near the triangular input closest from below to the 23-digit number consisting of fives. This is a search over selected intervals of input indices. Each row certifies a distinct member of A087597. The sequence ordinal of each row requires further coverage between this search and the contiguous prefix.

| Input index $n$ | A087597 member $T(n)$ | Output index $j$ | $D(T(n))=T(j)$ |
|---:|---:|---:|---:|
| 333098297181 | 55477237792607445421971 | 16156362676 | 130514027467301121826 |
| 333395920254 | 55576419821172461672385 | 6517386142 | 21238161065225515153 |

The difference words before removing leading zeros are respectively “0130514027467301121826” and “0021238161065225515153”. Their discriminants $8D+1$ are $32312725353^2$ and $13034772285^2$.

For a repdigit $R=d(10^L-1)/9$, take the integer center $c=(\lfloor\sqrt{8R+1}\rfloor-1)\mathbin{\rm div}2$. Near these centers, triangular inputs share an initial run of equal digits, reducing the size of their first differences. The search tested $c-250000000\le n\le c+250000000$ at 12 centers in the 150-billion-to-one-trillion range. These are $(L,d)=(23,2),\ldots,(23,9)$ and $(24,1),\ldots,(24,4)$. All twelve closed intervals were disjoint and completed successfully, covering 6,000,000,012 indices and returning the two rows above.

The numerical search used W109's original exact scanner, Git blob “e850e738529529fe852b53b7cd1edf9939859caf” in this repository. The [archived source](wide-search.cpp) changes its maximum allowed command-line index from one trillion to ten trillion. Its positive control at $n=66935936095$ matched the independently verified contiguous census, and the wider build also recovered $n=333395920254$. A separate digit-by-digit comparison at 100,000 deterministic large input indices found identical digit transforms. The square-root test in the scanner corrects its initial floating-point approximation with exact 128-bit integer products.

Run the following commands inside this folder to verify the individual positive certificates or repeat one search interval.

~~~sh
python3 verify.py
c++ -O3 -std=c++17 wide-search.cpp -o /tmp/a087597-wide-search
/tmp/a087597-wide-search 333083333332 333308333331
~~~

The compact certificates include the center and actual inclusive discovery interval. [Exact witness records](hits.json) · [Independent integer verifier](verify.py)

The later focused searches extended the repdigit-five center near 333 billion to radius 1.5 billion and tested radius one billion around 1333333333332 and 3333333333332. They found no additional members in those selected windows. Across all 44 disjoint component intervals, 12,500,000,014 indices were tested. The two 23-digit examples above are both larger than Sean A. Irvine's published 23-digit minimum, 11761708997091308611476. The 22-digit example found in the separate W125 contiguous search matches his published 22-digit minimum exactly. [All interval results](coverage.json) · [Authenticated OEIS comparison](OEIS_COMPARISON.md)
