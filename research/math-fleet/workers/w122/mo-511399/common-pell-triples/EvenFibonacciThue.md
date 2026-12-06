# Two Thue equations for the first even Fibonacci cubic

For $(a,b,c)=(1,260,7572528955128868381)$ the complete set of positive inputs through $10^{10000000}$ is

$$64,\quad7224942370114920,\quad29125111365880262,\quad480906613931044787928.$$

Nine of the ten surviving square-class triples are now classified at every height. Every further positive input is equivalent to a primitive odd solution in one of the two binary quartic equations below. The bound follows from exact continued fractions for the four positive quartic roots. The unconditional all-height solution lists of these two equations are still open here.

## Eliminating two whole square classes

The [previous proof](EvenFibonacciMillionDigits.md) classifies seven square classes at all heights, lists the four points with their ordinates and leaves classes 6, 7 and 9, using zero-based indices. Set $p=1447$. Then $p\mid c-1$ and $(c-1)/p\equiv74\pmod p$. In both classes 6 and 7 the first and third squarefree multipliers are units with opposite quadratic character modulo $p$. Thus $1+x$ and $1+cx$, which are equal modulo $p$, must vanish modulo $p$. Both have even valuation, so both vanish modulo $p^2$. Their difference $(c-1)x$ has valuation exactly one, a contradiction.

## The remaining class

Put $D=(c-1)/36$ and $E=c-260$. The last class has multipliers $D,E,DE$. Write $1+x=D U^2$, $1+260x=E V^2$, $1+cx=DE W^2$. Elimination gives

$$cU^2-EW^2=36,\qquad cV^2-260D W^2=1,\qquad U^2+259W^2=36V^2.$$

In particular $\gcd(V,W)=1$. Parametrizing the last conic gives
$$(U,W,6V)=\frac{g}{\ell}(s^2-259t^2,2st,s^2+259t^2),\qquad \gcd(s,t)=1.$$
Indeed $s/t=(6V+U)/W$ in lowest terms recovers these ratios. Here $g=\gcd(U,W,6V)$ divides 6. The gcd $\ell$ of the three integral forms divides $2\cdot259=518$. Its odd primes must divide both $s$ and 259, and occur only once because 259 is squarefree. For two odd parameters the middle form has 2-adic valuation one. In the mixed-parity case the other forms are odd.

The 32 pairs $g\mid6$, $\ell\mid518$ must satisfy
$$c(s^2-259t^2)^2-4E s^2t^2=(6\ell/g)^2.$$
Checking all primitive residue pairs modulo 64 leaves eight possibilities. Modulo 81 only $g=3$, $\ell=2d$ with $d\in\{1,7,37,259\}$ survive. Consequently $s,t$ are odd and $d\mid s$. Set $s=dr$ and $e=259/d$. Then
$$F_d(r,t)=c(dr^2-et^2)^2-4(c-260)r^2t^2=16.$$
Interchanging $r,t$ interchanges $d,e$. It suffices to solve $d=1$ and $d=7$. Conversely, given a primitive positive odd pair satisfying either equation, set
$$u=(dr^2-et^2)/2,\quad v=(dr^2+et^2)/4,\quad w=rt,\quad x=(c-1)u^2/4-1.$$
The numerators have the required parities since $d+e\equiv0\pmod4$. The equation gives the three square classes with $(U,V,W)=(3|u|,v,3w)$, and $x>0$. Both computations can use the same defining polynomial since $F_1(dr,t)=d^2 F_d(r,t)$. The right-hand sides for $F_1$ are 16 and 784, with the first coordinate of the second solution divisible by 7.

## Certified height bound

Write $L=\sqrt{260(c-1)/c}$ and $R=\sqrt{(c-260)/c}$. The positive roots of $F_d(z,1)$ are $(L-R)/d,(L+R)/d$, and the negative roots are their negatives. A positive solution has $z=r/t>1$, since at $0\le z\le1$ the first square has $|dz^2-e|\ge30$. From the lift, $u^2=((c-260)w^2+4)/c>w^2/2$ and $w=rt\ge t^2$, hence $x>t^4$. For $x\le10^h$, $h=10^7$, this gives $t<2^{\lceil5h/6\rceil}$ using $10^3<2^{10}$.

Let $\alpha$ be the nearer positive root. The distance to the other positive root is at least $R/d$, and each negative root has distance at least $(L-R)/d$. As $R>0.9$, $L-R>14$ and $d\le7$, factoring $F_d$ gives
$$|z-\alpha|\le\frac{16d}{c R(L-R)^2 t^4}<\frac1{ct^4}.$$
Legendre's criterion makes $r/t$ a continued-fraction convergent. If its next partial quotient is $a$, the convergent error is greater than $1/[(a+2)t^2]$. Thus $a+2> ct^2$ is necessary.

The verifier encloses each root between exact rational endpoints obtained from two integer square roots. It computes a common continued-fraction prefix through a convergent of denominator greater than $2^{8333334}$. Small leading blocks propose successive Euclidean quotient matrices. A proposed block is accepted only when the transformed pair remains positive and strictly decreasing. Reversing each step then recovers precisely the proposed quotients. The final unimodular matrix is checked against both endpoints of each interval. The quotient counts include the integral part.

| $d$ | Root | Quotients checked | Largest quotient |
|---:|---|---:|---:|
| 1 | $(L−R)/1$ | 4,867,727 | 33,992,532 |
| 1 | $(L+R)/1$ | 4,866,102 | 81,824,468 |
| 7 | $(L−R)/7$ | 4,868,177 | 4,856,075 |
| 7 | $(L+R)/7$ | 4,866,197 | 11,689,208 |

All four maxima are less than $c-2$. This excludes the remaining class for the stated bound. Run the [original seven-class certificate](verify-even-fibonacci.mjs) and the [new bound verifier](verify-even-fibonacci-thue.mjs) for a complete replay. The [PARI/GP driver](../even-fibonacci-thue/solve.py) requests an unconditional number-field initialization, then checks every returned pair against its binary form and its lift against the original cubic. Its all-height conclusion requires a completed run with both solution lists.
