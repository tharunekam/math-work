# Explicit exclusions for two coefficient triples

For each of the triples `(a,a+1,a+3)` and `(a,a+2,a+3)`, the census found **zero** positive integer pairs `(a,x)` giving a square product in the following inclusive rectangle:

$$
1\le a\le95{,}999{,}998,\qquad 1\le x\le3{,}333{,}333{,}333.
$$

The search covered additional pairs outside the rectangle. Its exact limits are expressed in the integer parameters below. The original six-input existence question allows coefficient triples of arbitrary shape and height.

## Square-factor search

Designate one square factor and write the remaining two, in increasing order, as $s u^2$ and $s v^2$. Their coefficient offsets are $l$ and $l+D$, and $s$ is a squarefree divisor of $D$. This covers every square product with at least one square factor by the classification in [GapThree.md](GapThree.md). Let $q=D/s$, $h=v-u$, and $k=v+u$. The census includes every witness for which some designation has $h\le100{,}000$.

The factor difference yields $qx=hk$. Writing $b=a+l$, expansion gives
$$
q(sh^2-4)=k\big((4b+2D)h-Dk\big).
$$
For each $h$ and $s$ the C++ search took the positive divisors $k$ of $q|sh^2-4|$. It required $u=(k-h)/2$, $x=hk/q$ and $a=(su^2-1)/x-l$ to be positive integers and tested the remaining factor for an integer square.

The exception $sh^2=4$ forces $s=1,h=2$. If the third factor has offset $l+e$ and square root $z$, then
$$
(Dz-(Du+2e))(Dz+(Du+2e))=4e(D-e).
$$
All offsets are distinct, so the right-hand side is nonzero. Both factors have absolute value at most $|4e(D-e)|$. Subtract them to obtain $|Du+2e|\le |4e(D-e)|$, hence the implemented upper bound $u\le (|4e(D-e)|+2|e|)/D$.

| Middle offset | Designated square offset | Divisor or exceptional sum candidates | Positive integral bases before third-square test | Witnesses |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 0 | 14,153,584 | 25,133 | 0 |
| 1 | 1 | 15,232,345 | 12,621 | 0 |
| 1 | 3 | 9,103,220 | 12,574 | 0 |
| 2 | 0 | 9,103,218 | 12,561 | 0 |
| 2 | 2 | 15,232,346 | 12,621 | 0 |
| 2 | 3 | 14,153,586 | 25,143 | 0 |

These candidate counts count branch visits. They include 76,978,299 divisor or exceptional sums and 100,653 positive integral bases.

## Three-nonsquare search

Write the factors as $(3u^2,2v^2,6w^2)$ or their reverse. The primitive Pythagorean parametrization gives $u=m^2-n^2$, $w=2mn$, $v=m^2+n^2$ with coprime $m>n>0$ of opposite parity. Put $D=2w^2-u^2$. The sign determines the orientation, $x=|D|$, and the smallest factor must equal $ax+1$. For $m\le20{,}000$ there were 55,296,814 primitive parameter pairs with $D>0$ and 25,764,203 with $D<0$. All failed the positive integral base test.

## Why the rectangle is covered

On the square-factor branch, $h^2 < (v-u)(v+u)=Dx/s\le3x$. Thus every $x\le\lfloor100{,}000^2/3\rfloor$ is covered for all positive $a$. On the three-nonsquare branch, $m^2=(v+u)/2\le v$ and $2v^2=(a+i)x+1$, with middle offset $i\le2$. Every pair with $(a+2)x+1\le2\cdot20{,}000^4$ is covered. The stated rectangle satisfies both inequalities; its largest value of $(a+2)x+1$ is 319,999,999,968,000,001.

## Independent checks and reproduction

Run `sh verify.sh` here with a C++17 compiler, Python, NumPy and SymPy. The two production programs use different integer reconstructions. The Python implementation factors with SymPy, recovers the coefficient from the larger paired factor, and tests the full product with the integer square root. On primitive triples it evaluates the homogeneous quartic $10m^2n^2-m^4-n^4$ and divides the common endpoint $3u^2-1$, subtracting 3 for the reflected base. The full replay compares every witness, each positive-integral-base count and both primitive-pair counts.

At $H=24,M=20$ the Python check also scans the full bounded interval of root sums without factoring and independently enumerates primitive triples by hypotenuse. Separate direct, unbounded-precision products cover every pair in $1\le a\le400$, $1\le x\le1000$ on each shape in the production replay. The C++ unit tests compare all divisors for integers through 4,096 with trial division, test immediately adjacent values around large perfect squares, exercise all three designated-square positions on the positive control $(4,9,16)$, and check rejection cases and command-line bounds.

The C++ code uses 64-bit integer divisors, inputs and primitive leg squares. In the square branch $k\le3H^2+12$, $hk\le H(3H^2+12)$ and $a< Dk/(4h)$ when the candidate tests reach the third factor. These bounds put the paired values and third-square test inside unsigned 128 bits. The floating square-root estimate is adjusted by exact integer comparisons in both directions. In the primitive branch $m^2\le4\cdot10^8$, $u<m^2$ and $w<2m^2$. All C++ integer intermediates fit unsigned 64 bits. The NumPy quartic intermediates fit signed 64 bits since $10m^2n^2<1.6\cdot10^{18}$ and $m^4+n^4<3.2\cdot10^{17}$. Python uses unbounded integers for the reconstructed full products.

[LocalConditions.lean](LocalConditions.lean) and [its checker output](local-conditions.log) record the formal local identities and restrictions. The bounded numerical exclusion comes from the programs and the parameter coverage argument above. [Production branch counts](census-counts.tsv) · [Witness table](witnesses-100000-20000.tsv) · [Independent production result](oracle-full.log) · [Independent small result](oracle-small.log).
