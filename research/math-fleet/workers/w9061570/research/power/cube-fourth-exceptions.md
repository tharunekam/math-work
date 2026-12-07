# Complete exceptions to strict decrease on cubes and fourth powers

Write $D(a)=10^{\operatorname{digits}(a)}$ for positive integers. A block $(p,a)$ sends a code $c$ to $(cD(p)+p)D(a)+a$. Adding one to this new code gives at most $(c+1)D(p)D(a)$. Fractions below therefore bound the ratio of code-plus-one to represented product. A ratio at most one gives strict decrease of the original code.

## Cubes

Let $m\ge2$. If the code of $m^3$ is at least $m^3$, then
$$
 m\mid 19{,}399{,}380=2^2\cdot3\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19.
$$

The possible leading 2-block has gain at most 3. Any 3-block contributes at most $100/27$ from its widths. Every later block at a prime at least five is nonincreasing. These bounds from the earlier block lemmas give the product budget $100/9$. When no leading 2 is present, use initial budget one before an optional 3.

* For $23\le p<100$, a block of exponent at least three has width-to-product ratio at most $1000/p^3\le1000/12167$. For $p\ge100$ it is at most $100/p^2\le1/100$. Either ratio absorbs the full $100/9$ budget.
* An exponent at least six at any $p\ge5$ contributes at most $10D(p)/p^6\le100/p^5\le100/3125$, again absorbing the budget. Since the exponent is a multiple of three, every such factor has exponent exactly three in a nondecreasing cube.
* A 3-block of exponent at least six contributes at most $100/729$, absorbing the possible initial factor three. Thus the cube's 3-exponent, if positive, is three.
* A first 2-block of exponent nine has exact initial ratio $30/512<27/100$. For $a\ge10$, $2D(a)+a+1\le21a+1$. The inequality $100(21a+1)\le27\cdot2^a$ holds at ten and follows by induction because $21(a+1)+1\le2(21a+1)$. This absorbs even the $100/27$ gain of a later 3-block. Thus the cube's first 2-exponent is three or six.

There are 383 divisors above one in the displayed fixed integer. Exact evaluation gives 33 strictly increasing cubes and zero fixed cubes. All remaining positive bases above one strictly decrease. The greatest exceptional base is 6,006. The accompanying code also independently factors and checks every base from 2 through 200,000.

## Fourth powers

For every $m\ge 2$, the code of $m^4$ is smaller than $m^4$ apart from $m=2,6$. The two exceptions give codes 24 and 2434 on inputs 16 and 1296.

The prior high-power theorem handles odd bases. On an even base the leading exponent is a positive multiple of four. If it is at least eight, the initial ratio is at most $30/64$ by the shift-six bound. A 3-block contributes at most $100/81$; all larger factors are nonincreasing. Their product is strictly below one. If the initial exponent is four, the exact ratio is $25/16$. Any $p\ge5$ factor of exponent at least four contributes at most $4/25$. For one-digit primes use $100/p^4$, and for larger primes use $100/p^3\le1/10$. Even after a 3-block the total ratio is then at most $25/81$. With only 2 and 3 in the support, a 3-exponent at least eight has gain at most $100/729$, which absorbs $25/16$. The remaining cases are the two stated direct evaluations.

The arithmetic here is an ordinary deduction using the previously established width bounds, with an exact finite replay for the cubic exceptions. Formal verification of these particular classifications is separate.
