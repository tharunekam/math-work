# Base-two logarithm enclosures at scale 10³⁰

Writing $S=10^{30}$, the formal results establish $k<S\log_2(x)<k+1$ for each row. Both inequalities are strict.

| $x$ | $k=\lfloor S\log_2(x)\rfloor$ |
| --- | ---: |
| $41/32$ | 357552004618083693165971307522 |
| $5/4$ | 321928094887362347870319429489 |
| $100006/100000$ | 86559105706133573143891833 |

For every integer $j$, the closed interval $[1-2^{-761},100006/100000]$ excludes $2^j41^v$ when $1\le v<1047649$, and excludes $2^j5\cdot41^v$ when $0\le v<806816$. The proof bounds the scaled logarithm of the lower endpoint strictly above $-1$, then transfers the three cells through the existing integer rotation certificate. The signed-power witnesses at the first admissible exponents are recorded in [the real-shift proof](Prime41LogEnclosuresRealShift.lean).

The [native Linux receipt](seven-module-linux.json) records strict Lean compilation and separate kernel replays for all seven modules, exact source and object hashes, and all twenty named axiom reports. The three cell theorems, the lower-endpoint theorem and both exclusions each use the standard axioms of proposition extensionality, classical choice and quotient soundness. Earlier proofs establish the [integer power bounds](https://github.com/tharunekam/math-work/pull/664) and the [generic logarithm implication](https://github.com/tharunekam/math-work/pull/679). An independent check uses [rational series intervals](https://github.com/tharunekam/math-work/pull/671).
