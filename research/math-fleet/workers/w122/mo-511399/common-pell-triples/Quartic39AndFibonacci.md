# The complete fiber at 39 and the first two recentered Fibonacci fibers

Each of the following triples has exactly four positive integral inputs $x$ for which $(1+ax)(1+bx)(1+cx)$ is square.

| $(a,b,c)$ | Complete positive inputs |
|---|---|
| $(1,1523,5366095804250)$ | 1,522 · 2,199,288 · 2,436,720 · 3,523,372,162 |
| $(1,40,1226703921)$ | 9 · 7,268,415 · 30,667,597 · 10,481,050,128 |
| $(1,40,8601511361)$ | 9 · 50,965,320 · 215,037,783 · 73,491,956,835 |

The first row is $t=39$ in the [quartic family](CompactQuarticFibers.md). This closes 42 of the 44 original values $2\le t\le45$ and every parameter in that interval except 35 and 45. The last two rows are the initial positive and negative examples in the Fibonacci-recentered construction, at $h=3$ and indices 2 and −4. That construction and its searches are preserved in [the preceding research packet](https://github.com/tharunekam/math-work/commit/d7f4157216815022329463ba4f80d8ccae7f0103).

Each row has exactly sixteen locally surviving square-class triples. The Fibonacci examples close directly with the existing split, paired, or single-orbit procedure. Four square classes in the quartic example use compact modular continued fractions. The squarefree multiples in the table are given in the original coefficient order.

| $(d_1,d_2,d_3)$ | Coefficient pair used | Norm-one unit length | Moduli |
|---|---|---:|---|
| $(5362572432086,8887048761426,20573180169009196179)$ | first and third | 34,941,024 | 360,360 |
| $(5366095804249,2314961,12422302509100069289)$ | first and second | 5,825,456 | 2,319,529 · 23 · 53 |
| $(5366095804249,176941201,949483436284878963049)$ | first and second | 60,694,614 | 2,319,529 |
| $(8167197814066978,247490842780318,872575277945803767042031)$ | first and third | 18,108,374 | 360,360 |

At modulus $1523^2=2319529$, the projections retain enough information to test divisibility in $H=2abx+a+b$ at the prime dividing the second coefficient. The first and fourth classes use the third coefficient to obtain a shorter continued fraction. Their congruence-line moduli can exceed the radicand. The verifier performs the initial continued-fraction steps with arbitrary-precision signed integers until the reduced complete quotients have bounded positive denominators. It then uses the exact recurrence in the companion paper. Starting the denominator lower bound at one after this prefix prolongs the enumeration safely. A second modular matrix pass uses the same signed prefix and restores each recorded coordinate modulo its selected modulus.

The certificate includes all square-root ordinates and every locally surviving class. Run `node verify-quartic39-fibonacci.mjs` to replay the three complete fibers. Run `node verify-compact-quartic-fibers.mjs` for the twelve prior curves.
