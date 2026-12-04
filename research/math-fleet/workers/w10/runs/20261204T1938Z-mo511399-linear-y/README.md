# Six-point interpolation with a linear coefficient of y

The full MO511399 problem remains open. This packet produces no admissible six-input witness, Lean proof or new PR. All files continue the already-claimed W10 root task.

## Construction and complete coefficient bound

Consider six distinct positive integer marks x_i, their elementary sums e_j, and P(X)=X^3+uX^2+hX+V. In the chart P(X)^2-X^2 K0 F(X)=product(X-x_i), with F(0)=1, necessarily V=±sqrt(e6) and h=-e5/(2V). Then D=K0=h^2+2uV-e4 and the cubic numerator has coefficients N3=2u+e1, N2=u^2+2h-e2, N1=2V+2uh+e3. Require D>0 and a rational square; this last condition is essential for the six ordinate values to be rational squares.

Let H=e1V-h^2+e4, K=2V+e3-he1, J=hH+VK. For A=a+b+c,C=abc of a proposed positive integral factorization, the exact identity HA=JC-K holds. If H=0 then VC=1, impossible for distinct positive integer slopes because |V|>=1 and C>=6. If J=0 then A=-K/H is fixed, and only a<=(A-3)/3 can be least slope. Otherwise, since A/C<=3/a^2 and 1/C<=1/a^3 for the least slope a, |J|a^3<=3|H|a+|K| bounds a effectively. After a is fixed, evaluating P(-1/a)^2=product(x_i+1/a) determines u in at most two ways. All remaining integer coefficients and exact square ordinates are checked without an upper cap on b,c. Both signs of V and both branch-root square signs are included.

The original rational invariant and coefficient-bound derivation were independently supplied by ownership_audit. The code clears all denominators into exact BigInt operations. The integer square-root routine switches to Newton iteration for large inputs; a 201-digit square and its neighboring nonsquare are checked by the replay.

## Complete finite mark census

For every sextet in {1,...,60}, all positive distinct integral coefficient triples in this particular chart are excluded. Of the possible sextets, exactly170153 have the necessary square product e6. Only63 survive with a positive least-slope bound, giving78 candidate least slopes in total, maximum7. None passes the necessary square test product(1+a*x_i). Thus no valid coefficient branch remains. There is no coefficient cutoff in this census. It says nothing about six-point configurations outside this interpolation chart or beyond the indicated mark domain.

A separate finite extension with all six inputs <=160, smallest input <=8, and least slope1..12 also gives no solution. That extension retains an explicit least-slope cap and is reported separately.

## Positive calibration and distinctness

The solver independently recovers the six-INTEGER-input control (a,b,c)=(1,1,24) at x=287,301,1247,2501,14455,521855 when its distinctness filter is deliberately relaxed ONLY for the control call. Ordinates are23904,25670,215904,612990,8514584,1846848384. Secants with common intercept-1040171 and slopes3541,661 produce the two triads [287,301,521855] and[1247,2501,14455]. The repeated coefficient1 disqualifies this control from MO511399. All actual searches preserve distinctness; no submission is made for it.

## Reproduction

Run node replay.cjs in this directory. solver.js and bound.js contain JavaScript function bodies loaded by new Function. replay.cjs reconstructs the entire <=60 census and the exact positive control, and compares the saved census fields. The independently stored wide-result.json records the larger explicitly capped extension; wide-sieve.js supplies its source.
