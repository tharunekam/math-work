# The three retained inputs determine the replacement coefficient

For positive integer $C$, all three of $3,80,3363$ are square inputs of $(1,2,C)$ exactly when $C=2$ or $C=542089$. The repeated coefficient $C=2$ is inadmissible for the original problem, leaving a unique distinct positive coefficient. The four positive marks already found on $(1,2,542089)$ are $3,80,3363,271043$. This theorem concerns the coefficient when the three specified inputs are fixed.

At these inputs $1+x$ is $2^2,9^2,58^2$. The kernels of $1+2x$ are $7,161,7$, so the required equations are
\[
 1+3C=7P^2,\quad 1+80C=161Q^2,\quad 1+3363C=7R^2.
\]
The first two give $H=480C+83$, $V=56PQ$ and $H^2-345V^2=77^2$. The unit $\epsilon=6761+364\sqrt{345}$ has norm one. For any positive $H+V\sqrt{345}$ of this norm, divide by a power of $\epsilon$ to put it between $77/\sqrt\epsilon$ and $77\sqrt\epsilon$. The resulting integral seed has $2\cdot345V^2\le77^2(6761-1)$. Testing that finite interval gives $(77,0),(107,\pm4),(307,\pm16),(1043,\pm56),(2453,\pm132)$. This reduction only needs an integral norm-one unit.

## All exponent sizes

Multiplying the three required factors gives a point on $Y^2=161(1+3C)(1+80C)(1+3363C)$. Put $D=129946320=161\cdot3\cdot80\cdot3363$, $U=DC$, $V'=DY$. The monic equation has roots $-e_i$, with $e_i=43315440,1624329,38640$. Write $A=\sum e_i$ and $B=\sum_{i<j}e_i e_j$. Then $Z=9U+3A,\ W=27V'$ give an integral short equation $W^2=Z^3+aZ+b$ with $a=81B-27A^2=-48782851617497067$. Its cubic discriminant is
\[
 \Delta=\prod_{i<j}(9(e_i-e_j))^2=4349990429570670750206429341301397383158333440000 .
\]
The explicit bound of Hajdu and Herendi has exponent $5\cdot10^{64}c_1\log c_1(c_1+\log c_2)$, with $c_1=(32/3)\sqrt{|\Delta|}(8+\tfrac12\log|\Delta|)^4$ and $c_2=10^4\max(16a^2,256|\Delta|^{2/3})$. Here $c_1<10^{34},c_2<10^{40}$ give $\log(1+C)<10^{137}$. For a norm seed as above, the absolute exponent is at most $\log(2H/77)/\log\epsilon+1/2$, hence is below $10^{138}$. [Hajdu–Herendi, Theorem 1](https://math.unideb.hu/sites/default/files/inline-files/ellracuj.pdf)

## Modular certificates

Index each seed by multiplication by $\epsilon^i$. The tables in the receipt impose the three necessary quadratic-residue conditions at each prime. The primary builder computes the full quadratic-algebra power. The independent verifier recomputes the period at every recorded prime and uses only the scalar trace recurrence for $H$ with different, denominator-free square tests. For the initial modulus $M=720720$ every surviving residue is centered at an actual small index. Seven seeds disappear entirely. The seed $(1043,-56)$ retains $0,2$ while $(1043,56)$ retains $0,-2$.

For each remaining index $a$, test $a+jM,\ 0\le j<q$ at the listed primes whose periods divide $Mq$. For every one of 72 different primes $q$ only $j=0$ survives. The resulting coprime prime factors and $M$ give a modulus with 163 digits in each branch. Thus the height bound forces the exponent to equal $a$. Exact inverse and forward multiplication give only $C=2$ and $542089$, both directly verified in all three square equations. The independent verifier checks 67 initial prime steps and 2,168 lift steps.

    node coefficient-three.mjs
    node coefficient-three.mjs rebuild
