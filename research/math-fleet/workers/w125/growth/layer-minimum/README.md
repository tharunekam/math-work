# The exact minimum digit transform at every decimal length

Let $T(n)=n(n+1)/2$. For a nonnegative integer $x$ with decimal digits $a_1,\ldots,a_L$, let $D(x)$ be the integer represented by $|a_1-a_2|,\ldots,|a_{L-1}-a_L|$. A one-digit input has transform zero. Define $M_L$ as the least $D(T(n))$ over all $L$-digit inputs $T(n)$, including zero at length one.

**Theorem.** Every minimizer can be found by checking at most 54 triangular numbers at an even length and at most 198 at an odd length $L\ge3$. Write $R_b=b(10^L-1)/9$ for the $L$-digit repdigit with digit $1\le b\le9$, and $c_b=\lfloor(\sqrt{8R_b+1}-1)/2\rfloor$. Retain indices in the input layer. The candidate intervals about the nine centers are

| Length | Inclusive candidates for center $c_b$ |
|---|---|
| Even $L$ | $c_b-2,\ldots,c_b+3$ |
| Odd $L\ge3$ | $c_b-10,\ldots,c_b+11$ |

At length one the four indices $0,1,2,3$ all attain zero.

## Proof

Suppose the first digit of $x$ is $b$, and $x\ne R_b$. If its initial run of equal digits has length $h$, the first nonzero digit of $D(x)$ has weight $10^{L-h-1}$. Since $x$ and $R_b$ share their first $h$ digits,

$$|x-R_b|<10^{L-h}\le10D(x).$$

Two explicit triangular inputs bound $M_L$. When $L=2s$ take $u=10^s$ and $n=2(u-1)/3$. Then

$$T(n)=(2u^2-u-1)/9=\frac{2(u-1)}9u+\frac{u-1}9.$$

Its decimal word consists of $s$ copies of 2 and $s$ copies of 1. Thus $M_L\le10^{s-1}$. When $L=2s-1\ge3$, take $n=(u-1)/3$. Its triangle $(u^2+u-2)/18$ consists of $s-1$ copies of 5, a 6, and $s-1$ copies of 1. Consequently $M_L\le15\cdot10^{s-2}$.

Let $x=T(n)$ minimize $D$ in its layer. If $x=R_b$, its index equals $c_b$. Otherwise use $g=\sqrt{2\cdot10^{L-1}}$. For $n\le c_b$, we have $n+1>g$, by $(n+1)^2>2T(n)\ge g^2$. Therefore

$$(c_b-n)g\le R_b-T(n)<10M_L.$$

The first inequality remains true when $n=c_b$. For $n\ge c_b+1$, the inequalities $T(c_b+1)>R_b$ and $(c_b+2)^2>2T(c_b+1)$ give $c_b+2>g$. Summing the successive triangular gaps gives

$$(n-c_b-1)g\le T(n)-R_b<10M_L.$$

The explicit bounds imply $10M_L/g\le\sqrt5$ at even lengths and $10M_L/g\le15/\sqrt2$ at odd lengths. Taking the integer parts gives exactly the stated candidate intervals. Evaluating every retained candidate obtains all ties. ∎

## The 24-digit layer

The 51 distinct in-range candidates give

$$M_{24}=42242633620.$$

The unique attaining input index is $n=1054092553389$. A separate decimal-prefix branch-and-bound checked the same minimum by expanding 82 prefixes and directly evaluating 8072 inputs. Both algorithms use arbitrary-precision integer arithmetic for every triangular boundary. The transform minimum concerns all triangular inputs; membership in A087597 additionally requires the output to be triangular.

The independent exhaustive control in the command below compares every minimizing value and every tie at each length 1 through 10.

~~~sh
python3 minimum.py 24 --check-small
~~~
