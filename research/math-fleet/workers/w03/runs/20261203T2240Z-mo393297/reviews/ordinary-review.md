# Independent review of the MO393297 counterexample

**Verdict.** The ordinary proof establishes every conjunct and the quantifier order of the pending theorem `OMA.S_mo_393297.main`. Its counterexample disproves the displayed estimate in the source at the specified horizon. An assertion allowing the horizon to be chosen sufficiently small remains a separate question.

## Objects reviewed

| Object | SHA-256 |
| --- | --- |
| `research/PROOF.md` | `f80a0c2f12b9efc777f349d57d95067eaa5655b864bc09a7ccec2fbf1bb6662c` |
| `OMAStatements/S_mo_393297.lean` | `0472095844ef0c1c448d1cf313bd755dcacd9353795db3971abde153f557b2e3` |
| `../mo393297-admission/ADMISSION_REVIEW.json` | `97e20c5542894fccfbc6fab99498360a652072fe78f26c15517a17b7bcb8ea1b` |
| `construction.lean` | `829942c0dfac6221fbed5e69b88474b68923a4736e76e2fbf84f30a2b430e918` |
| `integral-bounds.lean` | `35fa9281c61e1216aad7b8048711eeffc5265c22ac622acb2f05062dce92ae3e` |

I computed the Git blob ID of the local statement as `5a1ac602422527e1811e8def18236a3a8708727a`. It matches the admission record for `marcusbuffett`'s statement PR 159007 at head `048a5ca3e89f31a1ec1f3bb522c325a6bb61b26a`. The statement and its scalar counterexample direction are credited to that author. I also inspected the original question text in the saved Stack Exchange response `../next-root-scout/mo-393297.source.json`. [MathOverflow question](https://mathoverflow.net/questions/393297)

## Equation, regularity, and traces

Write $f$ for the standard smooth transition, with $0\le f\le1$, $f(s)=0$ for $s\le0$, and $f(s)=1$ for $s\ge1$. The witnesses $v(t,x)=f(t)$ and $y(t,x)=2f(t-x)$ are globally smooth by composition with linear maps. Differentiation gives $y_t=2f'(t-x)$ and $y_x=-2f'(t-x)$. The boundary trace is $y(t,0)=2f(t)=2v(t,1)$. For every $x\in[0,1]$, $y(0,x)=2f(-x)=0$, including both endpoints. These equalities hold on all the sets quantified in the statement.

The source permits the scalar coefficients $D=1$, $B=0$, $G=0$, $K=2$ and the rectangle $T=4$, $\ell=1$. The forcing norm vanishes for every positive allowance $R$. At each time, the input is constant in space with absolute value at most one and spatial derivative zero. It therefore belongs uniformly to $H^1(0,1)$ and is continuous in time as an $H^1$-valued function. The traces are classical.

## Real values of all norms

`spaceL2` integrates the square over an interval of length one and takes the nonnegative square root. For every real $t$, the input value is $f(t)$ and the output value lies in $[0,2]$. The output integrand is jointly continuous and bounded. Dominated convergence on $[0,1]$ gives continuity in $t$ of its integral, and composition with square root preserves continuity. The input norm is continuous directly. Thus both spatial norms are measurable, nonnegative, and everywhere finite.

On $(1,4)$ the spatial input norm is one. On $(2,4)$ the spatial output norm is two, since $t-x>1$ throughout $[0,1]$. For volume restricted to $(0,4)$, those sets have measures three and two. Every proposed essential upper bound below the relevant plateau value fails on that entire plateau. The global upper bounds supply the reverse inequalities for the essential suprema of the absolute spatial norms. Their extended-nonnegative-real values are exactly one and two before `toReal`. Endpoint conventions for the interval integrals, and time restriction to the open strip, do not change these values.

The squared input boundary trace is bounded above by one on $[0,4]$, so its integral is at most four. On $[2,3]$, $y(t,1)=2f(t-1)=2$. The integral of its square on that subinterval is four and the integrand is nonnegative on the entire time interval. Thus its full integral is at least four. Taking square roots gives $\mathrm{boundaryL2}(v)\le2$ and $\mathrm{boundaryL2}(y)\ge2$. Both integrals are finite because the traces are bounded and continuous.

## Quantifier order and source interpretation

Choose the above pair once. For any $M>0$, the output expression is at least $2+2M$ and half the input expression is at most $1/2+M$. Their difference is at least $3/2+M>0$. This proves the displayed strict inequality of the existential Lean theorem. It also refutes any uniform $M$ for these scalar coefficients and this horizon in the source. The original question's final discussion considers making $T$ or $R$ small. The fixed choice $T=4$ leaves open a theorem quantified over sufficiently small $T$.

## Formal verification scope

I inspected the listed construction and integral fragments. Their assertions use the statement's actual interval integral definitions and match the identities and bounds above. The saved integral checker receipt records a zero exit for that fragment and its construction dependency. A review of an assembled Lean solution with its type guard, axiom dependencies and checker output requires that solution's own exact bytes and receipts. This ordinary review records no upstream submission, acceptance or merge.
