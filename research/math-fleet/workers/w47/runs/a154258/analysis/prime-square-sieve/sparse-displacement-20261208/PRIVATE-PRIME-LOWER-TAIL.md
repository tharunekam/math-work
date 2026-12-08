# Simultaneous logarithmically many private prime divisors of near-square residuals

Independent W47 lane; actual H2 search obstruction, not a solution or a counterexample to H2. This strengthens the earlier near-square composite exclusion without modifying the foreground's whole-shell certificates, nearest-neighbour laws or finite-characteristic models.

## Statement

Let S be the set of eligible shifts F_i+F_j^2 (i,j>=2, at least one Fibonacci value odd). Fix 0<a<1/5, let L=log X, B=floor(exp(L^a)), and D=(S-S) intersect [-B,B]. There are positive constants c,delta and fixed exponents a<b<g<1 such that for all sufficiently large X, outside O_a(X/L^(1+delta)) prime roots m in (X,2X], the following holds simultaneously:

* For every nonzero d in D, except possibly one **signed nonsquare squareclass** (depending on X), m^2-d has at least floor(c log L) distinct prime divisors in (exp(L^b),exp(L^g)].
* These divisors are private to their displacement: no such prime can divide m^2-d' for any other d' in [-B,B].
* Every nonzero square d is included without any exceptional-character qualification. The central d=0 is excluded from the assertion. In particular, for every eligible H2 input, any noncentral residual on the side opposite the exceptional signed squareclass has at least floor(c log log X) distinct proper prime factors in this subpower interval.

Thus the previous almost-all one-sided obstruction is stronger than mere compositeness: the number of separate proper factors diverges uniformly, even across the full displacement dictionary, on that side. On the arbitrarily large good scales from e0cf229ffd0851a565b2a10a9400141f1fa208ab the statement is two-sided. Under Dirichlet GRH the same assertion holds on every large dyadic interval for a<1/4. No assertion is made that the full residuals outside the radius are composite or prime.

## Inputs and weighted sieve

Use the already recorded stabilization/dictionary bound |D|=O(L^(4a)), 4e50dcd354897a2fdda0794e03af95ac56531884, and the uniform character estimate with at most one Page exception from e0cf229ffd0851a565b2a10a9400141f1fa208ab. The latter gives

    sum_{w<q<=z, q prime} chi_d(q)/q=o(1),

uniformly for nonexceptional nonsquare d, w=exp(L^b), z=exp(L^g), with a<b<g<1; q>w>B, so q never divides a nonzero d in the dictionary. If d is a nonzero integer square the root count is 2 rather than 1+chi_d(q), giving a stronger lower bound. For d<0 use the signed squarefree kernel, not its absolute value.

Let N_d(m) count distinct primes q in (w,z] dividing m^2-d. For any fixed real t in (0,1), construct nonnegative local weights f_q(m) as follows: f_q=1 if q divides m; for q>w and q dividing m^2-d set f_q=1-t; otherwise f_q=0. The first two cases are disjoint since q>w>B. Only primes q<=z are used. For prime m in (X,2X], the product of (1-f_q(m)) is exactly t^N_d(m), since m>z. For all integer m the product is nonnegative. The residue-average of f_q is

    alpha_q = (1+(1-t)rho_d(q) * 1_{q>w})/q,
    rho_d(q) = #{x mod q: x^2=d mod q}.

For nonexceptional d (and also with >= in the square case), the reciprocal sum satisfies

    sum_{q<=z} alpha_q >= [g+(1-t)(g-b)] log L + O(1),

by Mertens and the preceding character estimate. Also sum alpha_q <=3 log L+O(1).

To bound the integer sum of the product, take K the least even integer >=100 log L. Weighted Bonferroni is valid pointwise: realize f_q(m) as probabilities of independent Bernoulli events for fixed m, and apply the usual upper even-truncation inequality for the probability of no events. For a subset A of primes the sum over integers m in (X,2X] of product_{q in A} f_q(m) equals X product_{q in A} alpha_q + O(3^|A|) by CRT; at most three residue classes have nonzero weight at each prime and each product weight is <=1. The sum of absolute errors over |A|<=K is O((K+1)(1+3z)^K)=X^o(1). The omitted symmetric tail for the mean product is bounded by sum_{j>K} (sum alpha_q)^j/j! = O(L^-10). Consequently

    sum_{X<m<=2X, m prime} t^N_d(m)
        << X L^(-g-(1-t)(g-b))

uniformly over the stated d. This proof neither assumes independence of actual divisors nor discards the small-prime primality constraint on m.

## Lower-tail rate and simultaneous union

Let s=g-b and choose 0<c<s. On N_d(m)<=c log L, t^N_d(m)>=L^(c log t). Thus the number of such prime roots is

    << X L^(-g-(1-t)s+c log(1/t)).

Minimizing the displayed upper bound takes t=c/s. Define I_s(c)=s-c+c log(c/s). The union over the entire dictionary has size

    O(X L^(-g-I_s(c)+4a)).

To make the exponent >1, set e=(1-5a)/8, b=a+e, g=1-e. Then s-4a-(1-g)=1-5a-3e>0. Choose c>0 sufficiently small that c(1+log(s/c)) is less than half this margin. The claimed delta=g+I_s(c)-4a-1 is strictly positive. Floors can only weaken the resulting lower bound. Under GRH use b>0 arbitrarily small and g<1 arbitrarily close to 1, as in the prior character estimate; the analogous strict inequality is possible for a<1/4.

Finally q>w>2B for sufficiently large X, so q dividing two different residuals would divide their nonzero difference of absolute value <=2B, impossible. Also q<=z=X^o(1)<m^2-d, making all the counted factors proper. They can be taken to occur simply for almost all prime roots, by the prior uniform rough-squarefree theorem at 7540596027540308b94d73111b4c255437cfa6cb (choose its polylog threshold below w). For the zero displacement m^2 the assertion is explicitly not claimed. The exceptional character determines one signed squarefree kernel, so the opposite sign is completely covered.

All inequalities here are paper mathematics, not Lean kernel acceptance. The companion integer replay checks weighted CRT/Bonferroni and the lower-tail step on finite examples; it is not a proof of the analytic input or of the root conjecture.
