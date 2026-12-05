# Field verification of the H13–H15 integer Sidon witnesses

An integer set is Sidon here if each unordered pair, including a double, has a distinct integer sum. The verifier reads the marks from the witness JSON. From the construction parameters it uses only the first line, which lists the horizon, prime, generator, multiplier, rotation and original search bound. The search bound and all subsequent lines play no role in the Sidon test. The verifier also calculates the maximum dyadic ratio directly from the sorted marks.

| Horizon | Regular marks | Exceptional marks | Regular pairs certified algebraically | Sums involving an exceptional mark checked | Total unordered pairs | Maximum dyadic ratio |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 13 | 8,076 | 117 | 32,614,926 | 951,795 | 33,566,721 | 331759/147456 |
| 14 | 16,175 | 210 | 130,823,400 | 3,418,905 | 134,242,305 | 34593209/11534336 |
| 15 | 32,527 | 242 | 529,019,128 | 7,900,937 | 536,920,065 | 217102093/50331648 |

## Why the integer check is exhaustive

Let $p$ be an odd prime, $g$ a primitive root, $M=p(p-1)$, $u$ the multiplier and $s$ the rotation. The verifier checks primality by trial division, checks $\gcd(u,M)=1$, and verifies that the $p-1$ successive powers of $g$ exhaust the nonzero field elements. Decode a mark $x$ by $c=(x+s)u^{-1}\pmod M$. The graph condition is $c\bmod p=g^{c\bmod(p-1)}$ in the field. For each occupied graph coordinate keep the smallest mark. Every other mark is exceptional, including any larger lift of the same coordinate. The three packets respectively contain 8, 1 and 1 such additional lifts.

For a proposed integer sum $T=x+y$ of regular marks, set $C=(T+2s)u^{-1}\pmod M$. If the field coordinates of the summands are $A=g^i$ and $B=g^j$, then $A+B=C\bmod p$ and $AB=g^{C\bmod(p-1)}$. Thus $A,B$ are the roots of a specific monic quadratic over the field. Their unordered pair is unique, including when the roots coincide. Since the verifier kept just one integer per coordinate, this proves uniqueness of all regular–regular integer sums.

To check whether a sum $T$ involving an exceptional mark has a regular representation, the verifier calculates the half-sum $m=(A+B)/2$ in the field. A table of quadratic residues gives a square root of $m^2-AB$ when one exists. It looks up the two candidate coordinates $m\pm\sqrt{m^2-AB}$ among the retained marks, and reports a collision only when those integer marks actually sum to $T$. This last comparison handles different integer lifts with the same modular sum.

For each exceptional mark $x$, one sorted row contains $x+y$ for every regular mark $y$, plus $x+y$ for exceptional $y\geq x$. The rows enumerate every remaining unordered pair exactly once. Merging the sorted rows puts equal sums next to one another. The verifier checks neighboring sums for equality and looks up each sum in the regular graph. A collision report supplies both integer pairs.

With $n$ marks and $e$ exceptions, the number of integer sums examined is $e(n-e)+e(e+1)/2$. Sorting the marks, building the field tables and merging the rows costs $O(n\log(n+2)+p+en\log(e+2))$ arithmetic and dictionary operations. Auxiliary storage is $O(n+p)$. All integer sums and modular products use Python integers.

## Reproduction

From `finite/field-check`, run the following commands with Python 3.8 or later. The witness folders `H13`, `H14`, and `H15` are siblings of `field-check`.

```sh
for h in 13 14 15; do
  python3 verify_field.py "../H$h/H$h.json" "../H$h/H$h.params" | diff - "H$h-field.json"
done
python3 test_field.py | diff - controls.json
```

For packets stored elsewhere, pass the directory containing all three witness folders to `test_field.py --packet-root PATH`.

Each witness receipt binds the input JSON, the parameter header including its line ending, and the verifier source by SHA-256. The control receipt binds the test and verifier sources. Controls compare 15,300 small sets with complete integer pair enumeration and perform 13,500 direct checks of the modular recovery followed by integer lifting. Targeted examples cover both kinds of collision, diagonal pairs and a repeated modular coordinate with distinct integer sums. Replacing the third mark of each canonical witness by 2 produces the collision $0+2=1+1$ in all three cases.
