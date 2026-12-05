# No eleven consecutive A087597 input indices

Let $A=\{n\in\mathbb N:D(T(n))\text{ is triangular}\}$, with $T(n)=n(n+1)/2$ and $D$ the decimal adjacent-absolute-difference map. Every interval of 11 consecutive nonnegative integers contains an index outside $A$. More generally, if $\gcd(d,10)=1$ and $d>0$, then every 13-term arithmetic progression $a,a+d,\ldots,a+12d$ of nonnegative indices contains an index outside $A$.

The seven indices 6 through 12 all belong to $A$. The bounds 10 for consecutive runs and 12 for coprime-stride runs are exact for the periodic necessary tests below. The maximum length of a run of *true* consecutive solution indices is therefore between 7 and 10.

For $k=1,2$, let $p=5^k$, $q=10^{k+1}$ and $M=2q$. The triangle $T(n)$ modulo $q$ depends only on $n$ modulo $M$. Write its residue as a decimal word of length $k+1$, padding with zeros if necessary, and take the value $z$ of its $k$ adjacent absolute differences. If $T(n)\ge10^k$, these are the actual low digits of the transform and $z\equiv D(T(n))\pmod p$. Reject any index residue for which $z$ is not triangular modulo $p$. For the finitely many smaller triangles test actual membership separately and restore any rejected residue containing a genuine solution. Only the class $n=8\bmod 2000$ requires restoration at $k=2$; none does at $k=1$.

| Output modulus | Index period | Allowed index classes after restoration | Maximum run with stride one | Maximum over all strides coprime to ten |
|---:|---:|---:|---:|---:|
| 5 | 200 | 134 | 10 | 18 |
| 25 | 2000 | 1025 | 10 | 12 |

There are only three possible starting residues modulo 200 for eight consecutive hits: 195, 196, and 197. Nine hits require 195 or 196, and ten hits require 195. These lie immediately before an index divisible by 200. Both programs check every starting index modulo 2000 for these refinements.

For any stride coprime to ten, repeated addition of the stride cycles through every residue modulo the corresponding period. Checking one full cycle together with its wraparound finds the maximum over every starting position. The complete certificate has two implementations. The first enumerates triangular residues and scans doubled cycles. The second uses the equivalent condition that $8z+1$ be a square modulo the odd modulus, and starts each scan just beyond a rejection. Both verify the displayed table. Thus every actual solution run satisfies the claimed bounds.

~~~sh
python3 input_progressions.py
node input_progressions.mjs
~~~

[Exact counts](input_progressions.json) · [Python](input_progressions.py) · [Independent JavaScript checker](input_progressions.mjs).
