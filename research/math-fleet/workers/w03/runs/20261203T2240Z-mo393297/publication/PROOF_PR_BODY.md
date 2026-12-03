This batch adds `proofs/mo-393297.lean`. In #159007, @marcusbuffett formalized the statement and identified the scalar counterexample direction. I give explicit smooth witnesses and prove `OMA.solution` for every positive weight $M$.

Take $f$ to be Mathlib’s smooth transition from zero to one on $[0,1]$. Set $v(t,x)=f(t)$ and $y(t,x)=2f(t-x)$. With $D=1$, $B=G=0$, $K=2$, $T=4$ and $\ell=1$, differentiation gives $y_t+y_x=0$. The boundary identity is $y(t,0)=2v(t,1)$, and $y(0,x)=0$ throughout $[0,1]$.

The spatial $L^2$ norms are bounded above by 1 for $v$ and 2 for $y$. Both attain their bounds throughout $2<t<3$, so their time essential suprema are exactly 1 and 2. At $x=1$, the input trace has $L^2(0,4)$ norm at most 2. The output equals 2 on $[2,3]$, so its trace norm is at least 2. For the same pair and every $M>0$, half the weighted input is at most $1/2+M$, while the weighted output is at least $2+2M$. This disproves the displayed estimate at $T=4$. The question of a sufficiently small selectable horizon remains open here.

The ordinary argument and the Lean source received independent reviews. Lean 4.33.1 checked the exact statement type. Its axiom report for `OMA.solution` lists `propext`, `Classical.choice` and `Quot.sound`. {{PENDING_PROOF_AND_LEAN_RECEIPTS_LINK}}

Local run of the repository’s proof checker against the original statement from #159007 — {{PENDING_LOCAL_OFFICIAL_VERDICT_AND_RECEIPT}}. Recheck against the admitted statement on `main` — {{PENDING_CANONICAL_RECHECK_RECEIPT}}. The upstream batch job determines the proof’s acceptance and merge.
