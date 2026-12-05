# Frequency of failures of exact doubling at square lengths

Write $H(n)=h(n^2)$ and $d(n)=H(n)-n$. There are $\gg\sqrt X/\log X$ positive integers $n\le X$ for which $H(2n)<2H(n)$. In particular the eventual exact doubling inequality in Erdos30.erdos_30.R3.H1.R1.H1 is false. The conclusion allows jumps of size one and is compatible with the conjectured subpower error.

For every odd prime $q$, Singer provides a perfect cyclic difference set of $q+1$ marks modulo $M=q^2+q+1$. Its $q+1$ successive cyclic gaps are distinct positive integers: each gap is a distinct ordered difference of two marks. If every gap were at most $q+1$, their sum would be at most $(q+1)(q+2)/2<M$. Cutting at a gap of length at least $q+2$ gives diameter at most $M-(q+2)=q^2-1$. The representatives have distinct ordinary positive differences because the corresponding modular ordered differences are unique. After translation they are a Sidon subset of $[1,q^2]$, so $d(q)\ge1$.

Lindström's explicit bound gives $d(m)\le\sqrt m+1$ for every positive $m$. Take the least $J$ with $2^J\ge4q$. If $H(2n)\ge2H(n)$ at every $n=2^jq$, $0\le j<J$, then $d(2^Jq)\ge2^Jd(q)\ge2^J$. On the other hand $\sqrt{2^J q}+1\le 2^J/2+1<2^J$. Hence some such $n$ violates doubling. Its size satisfies $q\le n\le2^{J-1}q<4q^2$.

For distinct odd primes the sets $\{2^jq:j\ge0\}$ are disjoint by unique factorization. The failure count up to $X$ is therefore at least the number of odd primes at most $\sqrt X/2$, and the prime number theorem gives the claimed order lower bound. Only the sharper auxiliary statement is refuted. A doubling estimate with a subpower additive error remains possible, as does the full root.

The same finite iteration works with an arbitrary integer surplus $b\ge1$ at the starting index. If $d(q)\ge b$ and $H(2n)\ge 2H(n)-(b-1)$ along the initial orbit segment, induction gives $d(2^Jq)\ge2^J+b-1$. Thus one of these steps has $H(2n)\le2H(n)-b$.

## References

J. Singer, *A theorem in finite projective geometry and some applications to number theory*, Transactions of the American Mathematical Society 43 (1938), 377–385. https://doi.org/10.1090/S0002-9947-1938-1501951-4

B. Lindström, *An inequality for B₂-sequences*, Journal of Combinatorial Theory 6 (1969), 211–212. The formal-conjectures statement of the bound is erdos_30.variants.lindstrom. https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/30.lean
