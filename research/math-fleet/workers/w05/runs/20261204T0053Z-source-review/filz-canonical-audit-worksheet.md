# Filz prime-circle audit worksheet

**Targets.** Compare parent submission 140472 and complementary-case submission 87286 against the accepted revisions when their canonical files are available. The comparisons below use the publicly displayed propositions. All build, imported-definition and proof-dependency checks remain open. [Parent](https://lefttosolve.com/p/arxiv-1804.07104) · [R1.H2](https://lefttosolve.com/p/arxiv-1804.07104.R1.H2)

## What each proposition must say

Let $Q(n)$ mean that the numbers $1,\ldots,2n$ admit a cyclic ordering in which every sum of consecutive entries, including the closing pair, is prime. Chen, Fu and Guo's Conjecture 1 is $\forall n\in\mathbb N,\ n\ge2\Rightarrow Q(n)$. It has no auxiliary prime, coprimality or size hypotheses. Their Theorem 1.3 gives a sufficient condition: there are $1\le p_1<p_2\le 2n$, both prime except that $p_1=1$ is allowed, such that $2n+p_1$ and $2n+p_2$ are prime and $\gcd((p_2-p_1)/2,n)=1$. [Source, printed p. 3](https://arxiv.org/pdf/1804.07104#page=3)

The public H2 card displays this proposition:

~~~lean
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (¬ ∃ s < n, n.Coprime s ∧ (2*n+1).Prime ∧ (2*s+1).Prime ∧ (2*n+2*s+1).Prime) →
    ∃ a : Fin (2*n) ≃ Fin (2*n),
      ∀ k : Fin (2*n), ((a k).val + 1 + ((a (finRotate (2*n) k)).val + 1)).Prime
~~~

Call the entire existential statement inside the negation $P(n)$. The first-level H1 takes a witness of $P(n)$ and gives $Q(n)$. It is the special case $p_1=1$, $p_2=2s+1$ of Theorem 1.3. Primality of $2s+1$ entails $s\ge1$, and $s<n$ gives $p_2<2n$. The gcd condition becomes $\gcd(s,n)=1$. H2 gives $Q(n)$ under $\neg P(n)$. Its premise rules out only that **special** certificate; other pairs $p_1,p_2$ from Theorem 1.3 may still exist. With H1 established, the universal conjecture and H2 imply one another by a case split on $P(n)$. [H1](https://lefttosolve.com/p/arxiv-1804.07104.R1.H1) · [H2](https://lefttosolve.com/p/arxiv-1804.07104.R1.H2)

**Two test inputs.** At $n=2$, $s=1$ gives the primes $5,3,7$, so H1 applies. At $n=4$, the required $2n+1=9$ is composite, so H2 genuinely applies. One test circle for the second case is $(1,2,3,8,5,6,7,4)$, with closing sum $4+1=5$. More generally every $n\equiv1\pmod3$ with $n\ge4$ belongs to the H2 branch, because $3\mid 2n+1$ and $2n+1>3$. The test inputs check the logical branches, not the universal proof.

## Checks on the frozen declarations

| Check | Evidence to record |
|---|---|
| Exact revisions | Pin statement, root proof, reduction, H2 proof, library and toolchain. Identify each fully qualified declaration separately. Distinguish the **definition of H2 as a proposition** from the **theorem inhabiting H2**. |
| Uniform range | Elaborated root type quantifies over every natural $n\ge2$. H2 has exactly the same range and cycle conclusion; its negation scopes over the whole existential certificate. |
| Labels and bijection | The witness is an actual equivalence on all of $\mathrm{Fin}(2n)$. Both output values gain 1 **after** conversion to natural numbers. Thus each number $1,\ldots,2n$ occurs exactly once; the addition of labels has no modular overflow. |
| Full cycle | Resolve the exact rotation constant. Record its definition or a pinned lemma showing all $2n$ positions lie in one orbit. For standard successor, $(\operatorname{rotate}(k)).\mathrm{val}=(k.\mathrm{val}+1)\bmod(2n)$, including the last-to-first edge. A cyclic predecessor is equivalent; a product of disjoint shorter cycles would change the problem. |
| True natural primality | Resolve the postfixed Prime predicate and the numeral/addition instances in the root and both branches. Record that they elaborate to ordinary natural-number primality and sums, or cite their proved equivalents. Check all three predicates in $P(n)$ as well as the cycle-edge predicate. |
| Kernel and dependencies | Rebuild in the pinned environment. Record the exact types and transitive axiom reports for the **proof declarations** of the root and H2. Follow imports actually used, including any black-box proof of the complementary case. Check for dependence on an admitted statement placeholder, extra local axiom, unresolved hypothesis or circular exported result. Compare the observed axioms with the checker's stated trust policy. |
| Mathematical coverage | Identify the proof term that establishes $Q(n)$ in the complementary case. If it invokes an eventual result with threshold $n_0$, locate how the proof covers $2\le n<n_0$. An infinite-family theorem, a matching, or a finite calculation alone does not establish the quantified root. Record the actual argument or dependency that supplies the missing range. |

The proof of the parent may use a different route from the displayed reduction tree. Record its actual dependencies before attributing the result to either child. The status of an alternative grandchild does not determine those dependencies. Site confirmation remains separate from this source worksheet. [Parent](https://lefttosolve.com/p/arxiv-1804.07104) · [Yue-Feng She, Theorem 1.1](https://arxiv.org/abs/2609.19114)
