# Enlarged five-cycle collar

Status: implementation submitted for kernel checking; the exact H1 target remains open with one final hole.

For deleted weight e≤1/40, the old good-class bounds give 1/5−e≤y_i≤1/5+e. If X=y+z, sum z=e, and z≥0, each full independent pair S and its distinct pivot k satisfy 3 S+X_k≤7/5+4e≤3/2. Therefore every pivot fraction λ=(1/2−S)/X_k is at least1/3. The two full-pair masks sharing a pivot partition its complement, so their fractions sum to1 and each is at most2/3.

The diagonal average coefficient is at most4/10+(2/3)/10=7/15. Every other illegal pair is at most1/3. Legal pairs retain their1/15 lower bound. Triangle-freeness charges illegal ordered mass I to missing ordered mass D with I≤D/7, since each good class has mass≥7/40 and e≤1/40. Thus−D/15+(7/15)I≤0, preserving the template's cost≤1/25. This enlarges the previously checked1/50 collar without weakening the conclusion.

The new helper checks these11 statements. It is not used as a certified solver exclusion before kernel acceptance.

The same checkpoint also tests the compact1,840-pattern catalog, arbitrary bipartite energy bound, exact clipped and rational polygon region interfaces. Generic polygon and clipped-min lemmas already passed run47413349068; its two canonical-boundary errors and one rectangle-sum error are fixed here.
