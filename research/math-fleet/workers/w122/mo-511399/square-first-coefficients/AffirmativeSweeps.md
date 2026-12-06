# Positive coefficient constructions at square-index inputs

For fixed positive $a,b$, if $1+ax=m^2$, write $1+bx=du^2$ with $d$ squarefree. Then a third coefficient $c$ gives a square at $x$ exactly when $1+cx=ds^2$. Since $du^2\equiv1\bmod x$, all possible integers $s$ belong to $s\equiv u\rho\bmod x$, where $\rho^2\equiv1\bmod x$. The program constructs all these residues from prime powers by the Chinese remainder theorem, including all four possibilities modulo a power of two at least eight. Each progression gives every coefficient $c=(ds^2-1)/x$ up to the selected limit. Counting equal coefficients across different inputs produces candidate triples. The search normalizes coefficients by their gcd, multiplies inherited input marks by that gcd, then checks every original product through positive input one million and the integral regular input when present.

| Coefficient and index population | Primitive curves with 2, 3, 4, 5 inputs in the stated screen |
|---|---|
| $a=1,\ 2\le b\le16,\ b<c\le10^{12},\ 2\le m\le512$ | 1,200, 1,036, 19, 2 |
| $2\le a\le10,\ a<b\le a+20,\ b<c\le3\cdot10^{10},\ 2\le m\le320$ | 3,492, 1,313, 19, 3 |
| $a\in\{2,3,5,7,11\},\ a+21\le b\le a+100,\ b<c\le10^{11},\ 2\le m\le360$ | 5,584, 1,165, 22, 2 |

Each source triple qualifies at two or more square-index heights. The primitive curves in each row are deduplicated within that row. The five-input examples are previously published. Among the first-row raw pairs only $(1,2,542089)$ qualifies at three square indices, $2,9,58$. An independent smaller box enumerating every $2\le b<c\le400,000$, $m\le180$ gave 2,273 pairs at two heights and none at three, among 7,389,537 row incidences. Its one-million input sweep gave 2,031 two-input cases, 220 with three, 19 with four, and three with five.

Some exact positive outputs from the wider searches are listed below. Each row's stated inputs can also be checked directly by the control entry point.

| $a,b,c$ | Positive inputs |
|---|---|
| $1,2,542089$ | $3,80,3363,271043$ |
| $2,11,802001$ | $4,12,36454,39480$ |
| $3,4,216319$ | $1,8,2408,18026$ |
| $1,4,731089$ | $15,35,191,182771$ |
| $1,5,2372741$ | $3,355,54288,474547$ |

These finite searches are accompanied by the unbounded [coefficient covers](FiveCoefficientCovers.md) and the separate [initial reverse proof](CoefficientThree.md). Run the three population modes independently.

    node affirmative-sweep.mjs controls
    node affirmative-sweep.mjs unit-first
    node affirmative-sweep.mjs small
    node affirmative-sweep.mjs wide
