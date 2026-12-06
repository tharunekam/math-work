# Common square factors at two fixed inputs

For $B\ge3$, let $C_0(T)=2$, $C_1(T)=T$ and $C_{n+1}(T)=T C_n(T)-C_{n-1}(T)$. The positive integer sequence $E_i=(C_{2i+1}(B)-B)/(B(B^2-4))$ starts with $E_1=1$. With $E_0=0$, its recurrence is $E_{i+1}=(B^2-2)E_i-E_{i-1}+1$. The recurrence proves integrality. For $u=B(B-2)$, $v=B(B+2)$, both $1+uE_i$ and $1+vE_i$ are squares by the odd Chebyshev factorization. Thus each triple of different terms has both inputs. Division of coefficients by their common gcd $g$ multiplies the two inputs by $g$.

The 61 bases $3\le B\le64$ other than 4 supplied 123,464 triples from their respective first 24 terms. The search tested 1,234,482,631 noncontrol cases through primitive input 10,000. Every one of the 246,928 prescribed products was checked, and 355 products passed the modular sieve. Exact roots supplied 26 additional positive inputs on 26 curves. The previous base-four check separately uses 30 terms and input bound 20,000. [Base results](common-base-checks.json)

## All of the first fifteen positive coefficients for small input pairs

Given $1\le u<v$, write $P^2=1+ub$ and $Q^2=1+vb$. With $D=uv$ nonsquare, take the fundamental positive integer unit $A+L\sqrt D$. Both directions of the integer transformation

$$ (P,Q)\longmapsto(AP\pm uLQ,\ \pm vLP+AQ) $$

preserve the simultaneous-square equations with some integer coefficient. For $P,Q>0$, the first coordinate of the inverse is positive since $Q/P<\sqrt{v/u}$ and $A>L\sqrt D$. It is smaller than $P$ exactly when

$$ 2vP^2>(A+1)(v-u). $$

This follows by squaring $(A-1)P<uLQ$ and substituting the equations. Taking the absolute value of the second coordinate preserves its square. Every solution therefore descends to one of the explicitly tested seeds $1\le P\le\sqrt{(A+1)(v-u)/(2v)}$. Both unit directions from the seeds cover all solutions, up to coordinate signs. The positive magnitudes of the first coordinates in either direction satisfy $P_{j+1}=2AP_j-P_{j-1}$ with $P_1\ge P_0$. They increase strictly from the second step. Each direction therefore gives at least 15 distinct positive coefficients before any omitted exponent beyond 16. The least 15 coefficients of the merged ordered list are complete. The largest seed bound for these pairs was 28,994.

If $D$ is square, write $u=g s^2$ and $v=g t^2$ with $g=\gcd(u,v)$. Positive solutions then satisfy $(tP-sQ)(tP+sQ)=t^2-s^2$. Enumerating the positive divisors gives the entire finite list, including the empty cases.

Across the 378 pairs $1\le u<v\le28$, 359 were nonsplit and gave 163,345 source triples, searched through primitive input 3,000. The 19 split pairs supplied just one positive coefficient in total, namely 3 at $(u,v)=(1,16)$. All coefficients through 5,000 for each pair were independently checked by direct squaring, giving 1,890,000 comparisons. The search tested 489,831,209 noncontrol cases for the nonsplit pairs. There were 337 modular survivors, of which 232 were squares, counting repeated occurrences across presentations. [Pair results](small-input-pair-checks.json)

Combining every source triple from the two constructions, including the earlier base-four control, gave 221,448 distinct primitive triples from 290,869 presentations. All discovered marks from repeated presentations were merged before counting. Exactly 221,336 triples had two recorded inputs, 109 had three, and three had four. These are lower bounds on the number of positive inputs outside the tested ranges.

| Primitive coefficients with four recorded inputs | Inputs |
| --- | --- |
| 1, 3, 190 | 7, 8, 62, 120 |
| 1, 6, 595 | 5, 8, 48, 98 |
| 1, 11, 9890 | 10, 48, 168, 898 |

All three four-input curves occur among the original 95 classified curves. [Reproduce both searches and their union](general-input-pairs.mjs)
