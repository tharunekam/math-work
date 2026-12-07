# Why the unrestricted parent guard cannot replace the integer sieve

For any \(\varepsilon>0\) choose distinct integers \(d_m>m\) with \(\sum_{m\ge1}1/d_m<\varepsilon\). Choose pairwise disjoint infinite sets of primes \(T_m\subseteq\{p>d_m\}\) with \(\sum_{p\in T_m}1/p=\infty\) for each \(m\). Such sets exist by dovetailing disjoint finite prime blocks with reciprocal sum at least one, always beyond the relevant \(d_m\).

For each \(p\in T_m\), take the unique class modulo \(q=d_m p\) solving \(n\equiv m\bmod d_m,\ n\equiv0\bmod p\), activated at \(q\). All moduli are distinct since their largest prime divisors are distinct. The full Haar union \(U\) has measure at most \(\sum_m1/d_m<\varepsilon\), by containment in the parent cylinders.

At every integer \(m\), for every finite prime head \(J\), the untruncated potential \(\sum_{p>J}f_p(m)\) is infinite. All terms from its own \(T_m\) contribute \(1/p\). Consequently the high-weight event outside the fixed full prime head \(U_J\) has ordinary and logarithmic density \(1-\mu(U_J)>1-\varepsilon\) on the integers, for every finite threshold. The full Haar survivor estimate in [HazardAccounting.md](HazardAccounting.md) still holds, and the actual child sieve has ordinary density by [NaturalPrimeCofactor.md](NaturalPrimeCofactor.md). The counterexample concerns the proposed replacement of the truncated guard by the untruncated guard in integer averages. In particular, controlling its Haar tail alone cannot finish the unrestricted proof.

The related early-representative phenomenon in undelayed sieves appears in Francisco Araújo, [*Sarnak’s Program for Erdős Sieves. Part I*, Proposition 3.24](https://arxiv.org/abs/2602.24031).
