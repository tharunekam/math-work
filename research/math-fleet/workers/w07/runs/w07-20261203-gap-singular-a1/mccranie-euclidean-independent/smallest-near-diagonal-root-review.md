# Independent review of the smallest-order gap exclusion

Reviewed source: `../mccranie-euclidean-independent/smallest-near-diagonal.md`.

Source SHA-256: `0d302353f44b6c136f72746921997cf2fa237be41863d608ec9e47bccc204373`.

**Verdict: the written argument is valid under the cited, previously reviewed reductions.** If odd $k\ge3$ and primes $q<p<r$ satisfy the original equation at $n=q^9p^4r^2$, then $(p-q)^2>q$. This remains a restricted necessary condition; wider gaps, other exponent patterns, and McCranie's whole conjecture are unresolved. No Lean or official checker acceptance is asserted.

## Scope of this review

The reviewer was the coordinating root agent, separately from the manuscript's author. I read the complete manuscript, the smallest-order size/remainder reduction, the large-r coupled-remainder note, and the Euclidean-chain note. The inherited exclusion for $q<1024$ is an explicit dependency; its earlier enumeration was not rerun in this review.

Writing $s=p-q$, $T=p+q-1$, $J=T+2-4N$, I independently expanded
$4\ell=TJ-s^2+1$ and $4h=2q-s-1+J$. The inequalities $0<\ell<h$ imply
$0<J<1+s(s-2)/(2q+s-2)<2$. Hence $J=1$, $N=(p+q)/4$, and $\ell>q/4$.
(The subcase $s=2$ already contradicts the strict upper bound $J<1$; it introduces no exception.)

The estimate $r<2p^2$, followed by $0<R<1/100$, puts the positive integer $d$ below $101/100$, so $d=1$. The exact Euler identities give the two strict bounds for $gq^9$; the upper bound uses $g(S-q^9)\ge q^2>(k-1)q$. Their substitution at $d=1$ places the odd integer $g$ in $(1,3)$, an impossibility. The small-r case separately contradicts $p^5>q^6/3$.

I checked the three rational constants with Python's exact Fraction arithmetic:
$$
3(33/32)^5<4,\qquad
2(99/100)^2>1,\qquad
(512/511)(1024/511)(33/32)^{12}
=1667889514952984961/574211151512993792<3.
$$
These checks verify only the displayed rational inequalities, not the infinite theorem or its inherited prerequisites.

Finally, each stated Euclidean quotient in the descent section follows from its strict positive remainder bound. In this branch, fixing any two of $k,p,q$ fixes the third, then $\ell,d,r$. This excludes a distinct admissible descent holding those two coordinates fixed. It does not exclude transformations that change two or more of them.

Reviewed during the GitHub rate-limit pause on December 3, 2026 UTC. No repository traffic, publication, target claim, or upstream acceptance occurred in this review.

