# Which powers can start a longest Jacobsthal gap?

For the unrestricted maximum $H(k)$ over moduli with $k$ prime factors, write $H_d(k)$ for the analogue whose starting position must be a positive $d$-th power. This directory gives an exact answer to $H_d(k)=H(k)$ for every $d\ge1$ and all $k\le43$. It also computes $\min_{d\ge1} H_d(k)$ at every rank $1\le k\le100$. The [companion paper](../square-restricted-jacobsthal/README.md) gives the asymptotic lower bound, the original question, and exact square-start values.

## Exact laws at all exponents

The ordinary maximum is attained on a finite union of starting-position CRT cylinders. A cylinder gives fixed conditions $s^d\equiv r_p\pmod p$. It permits a starting power precisely when each congruence is solvable. CRT lets us use a large positive root and the ordinary physical-start interpretation then supplies a modulus. For $r_p=0$ solvability is automatic. Otherwise let $o_p$ be the multiplicative order of $r_p$ in $\mathbf F_p^\times$. For each prime $\ell\mid o_p$, impose

$$v_\ell(d)\le v_\ell(p-1)-v_\ell(o_p).$$

These inequalities are exactly the elementary cyclic-group criterion $o_p\mid(p-1)/\gcd(d,p-1)$. Intersect them over the fixed rows and take the union over cylinders. Remove a condition set if another one already contains its entire exponent set.

For the 296 actual cylinders in ranks 2–43 and the elementary rank 1, every bound in the resulting minimal presentation is $v_\ell(d)\le0$. The [57 retained choices](power-exponents.json) therefore have an especially simple interpretation: $H_d(k)=H(k)$ if and only if $d$ is coprime to at least one of the integers in the rank's list. The data also give the exact natural density of these exponents, obtained by inclusion–exclusion over the alternatives and multiplication of $(1-1/\ell)$ over each union of prime factors. For instance at rank 16 the two alternatives are coprimality to $330$ or $42$, with density $74/231$. Rank 43 has one option, coprimality to $269297717589790890$. At ranks 1–4 every exponent works. All other ranks through 43 require an odd exponent.

This calculation depends on the published ordinary balanced-cover enumeration and the physical-start reconstruction in [PR 536](https://github.com/tharunekam/math-work/pull/536) and [PR 541](https://github.com/tharunekam/math-work/pull/541). The verifier independently derives restrictions using a primitive root and a discrete logarithm at each prime, checks all rational densities, and directly tests 8,600 rank–exponent pairs. The same test works for starts $f(s)$ for any nonconstant integer polynomial growing to $+\infty$: replace the cyclic-group calculation by membership of $r_p$ in $f(\mathbf F_p)$.

## The minimum over all exponents

Given a window of $W$ sites, permit each prime $p<W$ to cover either $0$ or $-1$ modulo $p$, with one residue per distinct prime. Each remaining site may be paid for by a distinct singleton label, at the same unit cost. This gives the exact rank needed to cover this window for *every* exponent, allowing the modulus and start to depend on that exponent.

Indeed, $0$ and $1$ are $d$-th powers for every $d$. For any remaining $t$, choose a fresh prime dividing $1+d^d t^{d-1}j^d$ with $j$ divisible by all forbidden primes; this supplies a root of $-t$. Conversely take $d=\operatorname{lcm}_{p<W}(p-1)$ with empty lcm equal to 1. Each nonzero $d$-th power at a candidate multisite prime is then 1. A prime $p\ge W$ hits at most one site. This proves the exact characterization independently of the ordinary-rank tables. Moreover the first impossible width $W$ gives a *single concrete exponent* attaining the minimum, and any multiple of that exponent also attains it.

[Exact minima and lower assignments through rank 100](minimum-ranks.json) satisfy $\min_d H_d(25)=142$, $\min_d H_d(50)=385$, and $\min_d H_d(100)=997$. The first enumeration searched candidates in increasing prime order, visiting 45,443 states on the 100 upper obstructions. The independent branch order chose the second forced prime or the largest available capacity before recursing and visited 50,064 states. Both independently checked the lower assignments. Run `python3 verify_exponents.py` and `python3 verify_minimum.py` in this directory.

The Rankin lower construction also works uniformly in this minimum. Ford, Heath-Brown and Konyagin's [proof of Lemma 4.1, up to the definition of the set U](https://arxiv.org/pdf/1411.6543) uses precisely the residues $0,-1$ and leaves $O(x/\log x)$ sites at height $c x\log x\log_3x/(\log_2x)^2$, with a fixed sufficiently small absolute $c>0$. Patch every remaining positive site singly as above. At most $C x/\log x$ distinct labels suffice for every $d$, with an absolute constant since the precover and its budget are independent of $d$. Taking $x=c' k\log k$ gives $\min_d H_d(k)\gg k(\log k)^2\log_3 k/(\log_2 k)^2$. The chosen prime sizes may depend on $d$ in this uniform-in-degree assertion.
