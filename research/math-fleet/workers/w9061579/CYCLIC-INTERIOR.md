# Exact interior test without enumerating a recurring word

Let $P$ be a fixed rational polynomial with positive leading coefficient, taking integer values at $X=10^k$ on the eventual exponent class where $k$ is a multiple of all prime-to-ten denominator periods. Write $M=T(P)=\sum c_i X^i$. On this class let $H$ be the eventual polynomial for the ordinary adjacent-digit transform of $M(X)$, as in W125's polynomial stability theorem. The number $H(1)$ can be evaluated using rational arithmetic with running time polynomial in the degree and the bit lengths of the coefficients, without constructing a recurring digit word. Any infinite family on this class must pass the test $8H(1)+1\in\mathbb Q^2$ when its eventual discriminant is a polynomial square. If the rigidity criterion instead allows a monomial times a square after reparametrizing, its value at 1 still must pass this test.

For the $i$th base-$X$ block put $A_i=\sum_{j\ge i}c_jX^{j-i}$. The numbers $e_i=A_i-\lfloor M/X^i\rfloor$ are eventually fixed: they are the fractional part of $A_i$, raised from zero to one exactly when the dominant lower term of $M/X^i$ is negative. Fractional parts are computed by the CRT, taking $X\equiv1$ modulo the prime-to-ten denominator part and $X\equiv0$ modulo the 2,5 part. Hence the padded source block is

$$B_i(X)=\lfloor M/X^i\rfloor-X\lfloor M/X^{i+1}\rfloor=e_{i+1}X+c_i-e_i=\lambda X+\mu.$$

Its preceding digit $d$ is the eventually fixed units digit of the next block, or zero above the top block. Take $0\le\lambda<1$ and $r=\{\lambda X\}$, computed by the same CRT. The unedited block $B^0=\lfloor\lambda X\rfloor$ has final digit $u\equiv-r\pmod{10}$ in the 10-adic sense. For the padded fractional edge map $\Phi_d$, which places the first difference at the tenths place, splitting the decimal at position $k$ gives the exact identity

$$E_d(B^0)=X\Phi_d(\lambda)-\Phi_u(r).$$

The value of this affine expression at $X=1$ is effectively finite. If $q$ is the denominator of $\lambda$, the denominator of $\lambda-r$ divides the 2,5 part of $q$: multiply $\lambda(1-X)$ by its complement and use $X\equiv1$ at every prime-to-ten factor. Consequently the two ordinary fractional digit strings agree after at most $\max(v_2(q),v_5(q))$ digits. Their edge differences then agree one place later. Use the canonical terminating expansion for both.

The difference between the actual block and the unedited block is the fixed integer $\mu+r$. Their suffixes converge 10-adically to $\mu$ and $-r$. To calculate the edge correction, subtract the successive low-digit edge contributions for these two rationals until their residuals are equal or are both constant under the digit shift. At each step with reduced fraction $z$ and $p=\operatorname{digit}(z)$, replace $z$ by $(z-p)/10$. The residuals always differ by an integer and have a common prime-to-ten denominator. Both eventually enter $[-1,0]$ in logarithmically many steps in their numerators and denominators. There they either agree or are the two constant endpoints. For a negative edit to an interior terminating $\lambda$, choose the other decimal expansion: the reference block is $\lambda X-1$, its prefix is the expansion of $\lambda$ ending in nines, and its tail reference is $-1$. The two residuals now both stabilize to nine tails. The reference term at 1 is the finite edge transform of that lower expansion with predecessor $d$ (the subsequent all-nine tail contributes zero). This includes $\lambda=1$, whose reference contributes $|d-9|/10$. For $\lambda=0$ the valid block has $\mu\ge0$ and the zero-tail reference applies.

Sum these block values and subtract the highest edge from leading zero to the first nonzero digit, using the eventual decimal size and leading digit of $M$. Each base-$X$ positional multiplier evaluates to 1. All operations use bounded-size rational numerators and denominators determined by the input polynomial.

For the fresh period-four walk $7975$, use $P=(1010X^4+22X^2-628X-101)/303$. The phase-zero input periods divide 404. The leading discriminant coefficient is $16/9$, $H(0)=0$, and $H(1)=10$, giving an interior square $81$. Three direct chunk computations with $k=1212,2424,3636$ agree exactly with their affine rule for every base-$X$ output chunk. The discriminant is negative at $X=-1$, so this particular control fails the polynomial identity.

## Infinitely many primitive controls with a third square

For $j\ge2$ form the word $W_j=(7975)^j(3575)(7975)^j$, put $x_j=0.\overline{W_j}$, $b_j=(x_j-5/9)/(10/3)$, and

$$P_j(X)=\tfrac{10}{3}X^4+b_jX^2-(2+b_j)X-\tfrac13.$$

All internal and cyclic edges of $W_j$ equal 2, and the sole digit 3 makes each word primitive. W125's constructive-walk theorem gives leading discriminant coefficient $16/9$ for every $j$. The denominator of $b_j$ divides $10^{|W_j|}-1$: the numerator block and its all-fives comparison have equal units digits. Thus $P_j$ is integral on the chosen exponent class. At the lower end $T(P_j(0))=-1/9$ has every 10-adic digit equal to one, giving $H_j(0)=0$.

In addition **$H_j(1)=10$ for every $j\ge2$**. Write $b_*=22/303$ and $c_i(b)=[X^i]T(P_b)$. The coefficients in ascending order are

$$-1/9,\quad -(2+b)/6,\quad (2+b)^2/2+b/6,\quad -(2+b)b,\quad b^2/2+5/9,\quad -10(2+b)/3,\quad 10b/3,\quad 0,\quad 50/9.$$

Each $b_j$ agrees with $b_*$ modulo $10^{4j-1}$ in the 10-adic integers: the words share their last $4j$ digits, their denominators $10^{|W|}-1$ reduce to $-1$ at this precision and division by $10/3$ loses one digit. In particular $b_j$ is even, and all $c_i$ have prime-to-ten reduced denominators. Define $S_i(b)=\sum_{h\ge i}c_h(b)$. The phase-zero errors are $e_i=\{S_i\}$ except at a lower-term borrow; $S_0=1$ is fixed and every $S_i$ for $1\le i\le8$ is nonintegral below. The same fraction argument gives $r=\lambda$ for every block.

The words also share their first $4j$ digits, giving $|b_j-b_*|\le(3/10)10^{-4j}$. On $0\le b\le1/10$, $\sum_i|c_i'(b)|<12$. At the seed, the list below shows that every nonzero $e_i$ is more than $1/1000$ from every tenth. All the floors of $S_i$ and all leading fractional digits therefore agree. Each $c_i(b_j)-c_i(b_*)$ is divisible by $10^3$ in both local components: the most any coefficient loses is the factor 2 in its denominator. Consequently $e_i,\mu_i$ are also congruent modulo $10^3$ to their seed values.

| Block $i$ | $\lambda_i=e_{i+1}$ at $b_*$ | Preceding digit | Steps until equal low residuals | Contribution to $H(1)$ |
|---:|---:|---:|---:|---:|
| 0 | $1/9$ | 5 | 0 | $2/5$ |
| 1 | $415/909$ | 2 | 0 | $1/10$ |
| 2 | $27230/91809$ | 6 | 1 | $-9/5$ |
| 3 | $13682/30603$ | 9 | 0 | $3/10$ |
| 4 | $8/9$ | 8 | 1 | 1 |
| 5 | $725/909$ | 5 | 2 | 10 |
| 6 | $5/9$ | 5 | 0 | 0 |
| 7 | $5/9$ | 5 | 0 | 0 |
| 8 | 0 | 0 | 1 | 5 |

For each block the integer edit $\mu_i+\lambda_i=\lfloor S_i\rfloor-\lfloor S_{i+1}\rfloor$ stays fixed. The first three low digits of both $\mu_i$ and $-\lambda_i$ agree with the seed. Since the two seed residuals coincide after at most two shifts, the two edited residuals do too: after $t$ shifts their difference is the fixed edit minus the same difference of the first $t$ digits, divided by $10^t$. All contributing edge digits, including the one-digit lookahead, therefore agree. The fractional term is $(|d-a|-|u-a|)/10$ where $a=\lfloor10\lambda_i\rfloor$ and $u$ is the low digit of $-\lambda_i$. This term also agrees. Summing the column and subtracting the omitted leading edge $5$ proves the assertion. The case $j=1$ gives the same result by direct exact evaluation.

The infinitely many different coefficients and primitive periods therefore pass the leading square, the trailing square, and the interior discriminant $8H_j(1)+1=81$ simultaneously. Evaluation at a single interior point does not prove that the entire polynomial is a square.

## A sign obstruction for the entire family on the tested progression

For each block write t_i for its tabulated value at X=1 and σ_i=Φ_{d_i}(λ_i) for its slope. Then H(−1)=Σ_{i=0}^8 (−1)^i(t_i−2σ_i)−5. The leading-edge subtraction is 5X⁸ and has the same value at −1. For the seed, the first three slope digits as thousandths are (400,211,473,503,0,222,0,0,0); the error in each slope lies in [0,1/1000]. Taking the lower endpoint for every slope gives −10674/1000. Only the four odd indices can increase this value, by at most 2/1000 each. Therefore H_*(−1)≤−10666/1000. In all marker words j≥2, the preceding digit, the first fractional digit and each t_i agree with the seed. Hence |σ_i−σ_i*|≤1/10. The total change at −1 is at most 9/5 and 8H_j(−1)+1≤−69928/1000<0. This rules out a rational-polynomial square on the specified phase-zero progression for every j≥2. The tests at 0, 1 and the leading coefficient all pass; the negative evaluation supplies an independent rejection. Other exponent classes are outside this assertion.

## Reference implementation

The following Python program computes the rational block values at 1.

```python
"""Exact extrapolated H(1) of a polynomial's decimal edge transform."""
from fractions import Fraction as F
from math import isqrt


def phase(q):
    """Eventual residue of 10^k mod q when k is 0 mod the coprime part's order."""
    u = q
    for p in (2, 5):
        while u % p == 0:
            u //= p
    s = q // u
    return 0 if u == 1 else s * pow(s, -1, u)


def low(x):
    return x.numerator * pow(x.denominator, -1, 10) % 10


def shift(x):
    return (x - low(x)) / 10


def edge_delta(x, y):
    """Difference of the two 10-adic edge values when x−y is an integer."""
    assert (x-y).denominator == 1
    s = 0
    scale = 1
    while x != y:
        a, b = shift(x), shift(y)
        if a == x and b == y:
            break
        s += scale * (abs(low(x)-low(a)) - abs(low(y)-low(b)))
        scale *= 10
        x, y = a, b
    return s


def finite_phi_delta(d, x, e, y):
    """Subtract padded fractional edge maps when the ordinary tails coincide."""
    scale = 10
    s = F(0)
    while True:
        x *= 10
        y *= 10
        a, b = x // 1, y // 1
        s += F(abs(d-a) - abs(e-b), scale)
        x, y = x-a, y-b
        if x == y and a == b:
            return s
        d, e = a, b
        scale *= 10


def block(d, lam, mu):
    r = (lam * phase(lam.denominator)) % 1
    if r == 0 and mu < 0:
        # A negative edit to a terminating prefix borrows across its entire
        # zero tail. Start with the lower expansion instead, ending in nines.
        assert lam > 0 and mu.denominator == 1
        z, scale, head = lam, 10, F(0)
        while z != 1 or d != 9:
            t=10*z
            digit=-((-t)//1)-1
            head+=F(abs(d-digit),scale)
            d,z,scale=digit,t-digit,scale*10
        return head + edge_delta(mu,F(-1))
    return finite_phi_delta(d,lam,low(-r),r) + edge_delta(mu,-r)


def transform_value(p):
    """p is a low-coefficient-first list; P must be integral on this phase."""
    p = list(map(F,p))
    c = [F(0) for _ in range(2*len(p)-1)]
    for i, x in enumerate(p):
        c[i] += x/2
        for j,y in enumerate(p):
            c[i+j] += x*y/2
    q = 1
    from math import lcm
    for x in c:
        q = lcm(q,x.denominator)
    xp = phase(q)
    errors = []
    for i in range(len(c)):
        frac = sum(z * pow(xp,j,q) for j,z in enumerate(c[i:])) % 1
        if frac == 0 and next((t for t in reversed(c[:i]) if t),0) < 0:
            frac = F(1)
        errors.append(frac)
    assert errors[0]==0
    errors.append(F(0))
    mu = [x-a for x,a in zip(c,errors)]
    answer = sum(block(low(mu[i+1]) if i+1<len(mu) else 0, errors[i+1], mu[i]) for i in range(len(c)))
    # The augmented high-to-zero edge is absent from ordinary D.
    lead=c[-1]
    scale=F(1)
    while lead < scale:
        scale/=10
    while lead >= 10*scale:
        scale*=10
    if lead/scale == lead//scale:
        if next((z for z in reversed(c[:-1]) if z),0)<0:
            lead -= scale/100
            if lead<scale:
                scale/=10
    answer -= scale * (lead//scale)
    return answer


def square(x):
    return x>=0 and isqrt(x.numerator)**2 == x.numerator and isqrt(x.denominator)**2 == x.denominator


if __name__=='__main__':
    p=[F(-1,3),F(-628,303),F(22,303),0,F(10,3)]
    assert transform_value(p)==10
    print(transform_value(p))

```
