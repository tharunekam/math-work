# Counting the possible owners of large prime powers

For every $\eta>0$, all sufficiently large later starts $m$ satisfying one-way divisibility
$$
 M(m,k)\mid M(n,k),\qquad k>0,\quad n+k\le m,
$$
obey **$k<m^{11/24+\eta}$**. A version using only classical prime counting and the Baker–Harman–Pintz prime gap theorem gives $k\ll \sqrt m/\log m$. Both bounds are uniform in the earlier start and the length. For comparison, Danesh and Bianchetti's Theorem 23 (pp. 26–27) gives $m\gg k^{40/21}$ and $m-n\gg_\eta k^{3/2-\eta}$ for equal LCMs. The result here concerns the later start under the weaker one-way divisibility assumption. No effective threshold or priority claim is asserted.

## Upper bound from rational directions

Write $c=1.03883$. Earlier sections establish the following consequences of one-way divisibility.

* There is no later prime. Baker, Harman and Pintz give $k<2m^{0.525}$ for large $m$. In particular $k=o(m)$ and $\log k\le0.526\log m$.
* The ratio of interval centers is less than $3$, by the normalized defect bounds and paired offsets. Thus $n\ge m/4$ for large $m$. For each term pair $B/A=u/v$ in lowest terms, the later/earlier ratio is greater than one, and $\log(m/k)<2c(u+1)$. The selected-term argument proving this for every actual pair is in the middle section of `EXCEPTIONAL_STARTS.md`.

For $2\le Y\le m$, let $N(Y)$ count the later terms $B$ having at least one prime-power divisor $q>Y$. Choose one such divisor per term. Some earlier term $A$ is divisible by the same $q$, so the numerator of $B/A=u/v$ satisfies $u\le B/q\le2m/Y$. The preceding bound shows that $u\ge c_1\log m$ with an absolute $c_1>0$ for large $m$. All ratios of a later to an earlier term lie in
$$
 \left[\frac{m+1}{n+k},\frac{m+k}{n+1}\right],
$$
of width $(k-1)(m+n+k+1)/((n+1)(n+k))\ll k/m$. In a dyadic band $U\le u<2U$, all reduced denominators are less than $2U$ because $v<u$. Thus the band contains $\ll1+(k/m)U^2$ distinct directions; this is the spacing of reduced rationals. At most $1+k/U$ later terms lie on any one direction, since they are multiples of $u$. Summing dyadically from $U=c_1\log m$ to $2m/Y$ gives the uniform bound
$$
  N(Y)\ll \log m+\frac{k}{\log m}+\frac{k^2}{Y}
                                  +\frac{mk}{Y^2}. \tag{1}
$$
If the range of numerators is empty then $N(Y)=0$ directly. The two sums increasing with $U$ are geometric and evaluated at the largest band; the decreasing one is evaluated at the smallest, leaving only the count of bands as a logarithm.

## An elementary restriction beyond the square-root scale

Fix $\epsilon=1/100$ and take $Y=\epsilon k\log k$. It suffices to consider $k\ge\sqrt m/\log m$, since the asserted bound is immediate otherwise. In this range $k\to\infty$ and $\log k\ge0.49\log m$ for large $m$. The log of the product of all later terms is at least $k\log m$. The total log contribution from primes $p\le Y$ is at most
$$
 k\sum_{p\le Y}\frac{\log p}{p-1}+\pi(Y)\log(2m)
 =k(\log Y+O(1))+\pi(Y)\log(2m).
$$
For each power $p^e$, its number of multiples in the interval is at most $k/p^e+1$. For each fixed $p$, all the extra ones cost at most $\log(2m)$. The prime reciprocal log sum is the classical Mertens estimate. The prime number theorem gives $\pi(Y)/k=\epsilon+o(1)$, and $\log Y\le(0.526+o(1))\log m$. Thus at least $(0.464-o(1))k\log m$ comes from primes larger than $Y$. Each term carries at most $\log(2m)$, so $N(Y)\ge .4k$ for large $m$.

Let $C_0\ge1$ be an absolute constant valid in (1). The first three upper-bound terms in (1) are $o(k)$ uniformly in this range. Taking $m$ large gives $0.2k\le C_0mk/Y^2$, or $Y\le\sqrt{5C_0m}$. Since $Y\ge0.0049 k\log m$, this proves $k\ll\sqrt m/\log m$.

## A power bound from a published exponential-sum estimate

Now take $Y=\sqrt m\log m$. We prove that if $k\ge m^{11/24+\eta}$ then $N(Y)\ge0.4 k$, contradicting (1) and the elementary bound, which yield $N(Y)=o(k)$ uniformly for these $k$.

Let $\Lambda$ be von Mangoldt's function and $\psi(t)=t-\lfloor t\rfloor-1/2$. For $z=m$ and $z=m+k$ consider
$$
 R(z,Y)=\sum_{d\le Y}\Lambda(d)\psi(z/d).
$$
Liu, Wu and Yang's Proposition 4.1, equation (4.2), specialized to both exponent pairs $(1/2,1/2)$, gives for $1\le D\le z^{2/3}$
$$
 \left|\sum_{D<d\le2D}\Lambda(d)\psi(z/d)\right|
 \ll_\xi z^\xi\left[
 (z^2D^7)^{1/12}+D^{5/6}+(z^3D^2)^{1/9}
 +(z^3/D)^{1/6}\right],\qquad \xi>0. \tag{2}
$$
The authors display these four terms explicitly at the end of the proof of their proposition. They use the shift zero in their following Section 5. We use the common range $D\le z^{2/3}$ in the manuscript and the journal version. Dyadically split downwards from $Y$, using exactly intervals $(D,2D]$. Sum all terms with $d\ll m^{9/20}$ trivially in $O(m^{9/20}\log m)$. In the remaining bands, $D\gg m^{9/20}$ and $D\le\sqrt m\log m<z^{2/3}$, while $z\asymp m$. Up to fixed powers of $\log m$, the four exponents in (2) are at most
$$
 \frac{11}{24},\quad \frac5{12},\quad \frac49,\quad
 \frac12-\frac{9/20}{6}=\frac{17}{40},
$$
respectively. Each is at most $11/24$. Taking $\xi$ sufficiently small and absorbing logarithms proves uniformly at both endpoints, for every $\eta>0$,
$$
 |R(z,Y)|\ll_\eta m^{11/24+\eta/2}.
$$

Subtract the two floor sums. The total weight of all prime powers up to $Y$ appearing in the later terms, counted once for each power dividing a term, equals
$$
 \begin{aligned}
 \sum_{d\le Y}\Lambda(d)
 \left(\left\lfloor\frac{m+k}{d}\right\rfloor-
       \left\lfloor\frac m d\right\rfloor\right)
 &= k\sum_{d\le Y}\frac{\Lambda(d)}d+R(m,Y)-R(m+k,Y)\\
 &= k\log Y+O(k)+O_\eta(m^{11/24+\eta/2}).
 \end{aligned}
$$
The unrestricted weight over all $d$ is exactly $\sum_{B\in J}\log B\ge k\log m$. For $k\ge m^{11/24+\eta}$ the weight omitted above $Y$ is therefore at least $(1/2-o(1))k\log m$. Each term carries at most $\log(2m)$, so $N(Y)\ge0.4k$. The use of prime powers here matches precisely the divisibility property used in (1); no conversion to distinct large primes is required. This proves the stated power bound.

* K. Liu, J. Wu and Z. Yang, *A variant of the prime number theorem*, Indagationes Mathematicae 33 (2022), 388–396, Proposition 4.1 and the specialization just before Section 5. https://doi.org/10.1016/j.indag.2021.09.005
* Authors' manuscript, pp. 5–7. https://arxiv.org/pdf/2105.10844
* R. C. Baker, G. Harman and J. Pintz, *The difference between consecutive primes, II*, Theorem 1. https://doi.org/10.1112/plms/83.3.532
* P. Danesh and R. Bianchetti, *Prime-Power Transport and a Three-Site Reduction*, Theorem 23. https://doi.org/10.14445/22315373/IJMTT-V72I9P101
