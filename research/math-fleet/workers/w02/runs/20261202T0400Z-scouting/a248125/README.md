# OEIS A248125 research checkpoint

Zhi-Wei Sun conjectured in 2014 that for every positive integer $n$ there is $m>0$ such that $n+m$ divides $\binom{2n}{n}+\binom{2m}{m}$, with $m<n$ whenever $n>66$ except at 364 and 408. The original second clause remains unresolved. [Source with author, date, original statement and numerical data](https://oeis.org/A248125)

| Assertion | Certified range in this packet | Evidence |
| --- | --- | --- |
| A positive witness exists | Every positive integer $n$ | [Two-prime construction and finite cases](existence.md) |
| A smaller positive witness exists | $67\le n\le10^7$, except 364 and 408; every $n\ge 2^{2048}$ | [Exact finite check and effective analytic proof](strict-witnesses.md) |
| Neither listed exception has a smaller witness | 364 and 408 | [Exhaustive integer checker](verify_strict.py) |

The remaining integer interval is $10{,}000{,}001\le n\le2^{2048}-1$. This packet contains written mathematics and two directly executable Python checks. No Lean certificate or acceptance verdict has been obtained for these A248125 results.

From this directory with standard-library Python 3, run

```sh
python3 verify_finite.py
python3 verify_strict.py
```

No third-party Python packages or network access are required.
