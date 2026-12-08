# Discrete monotonicity of a four-role occupancy term

Fix the oversampling count $E$, the selected position count $r$, and the occupied regular-label counts $k_i$ of the four roles. Write $u=\sum_i k_i$, $N=q-E$, $A=N-r$, and $M=6q+E$. Assume $A>0$, every $k_i\le r$, $u\le2r$, and $3q\ge10E+9r$. The last condition is equivalent to $M\le9A$.

Let $(x)_j=\prod_{t=0}^{j-1}(x-t)$. After cancelling factors independent of $q$, the occupancy term is proportional to
\[
 W(q)=\frac{\prod_i (N)_{k_i}}{(M)_r^3}.
\]
The fixed factorials relating unordered and ordered selections cancel. The seven-slot populations, the coefficient of the slot-selection polynomial for each fixed occupancy, and the identity of which roles have each occupancy also give constants.

For each regular-label slot indexed by $t<k_i$, one step in $q$ changes its factor by
\[
 \frac{N+1-t}{N-t}=1+\frac1{N-t}\le1+\frac1A.
\]
The entire numerator thus increases by at most $(1+1/A)^u$. Each of the three denominator factors gains at least $(1+6/M)^r$, since
\[
 \frac{M+6-t}{M-t}=1+\frac6{M-t}\ge1+\frac6M
\]
for each $t<r$.

Put $b=6/M$. From $M\le9A$ we get $1/A\le3b/2$. For $b\ge0$,
\[
 (1+1/A)^2\le(1+3b/2)^2\le(1+b)^3.
\]
The second inequality follows by expansion: the right side exceeds the middle by $3b^2/4+b^3$. Since $u\le2r$, the numerator growth is at most the denominator growth. Consequently $W(q+1)\le W(q)$. The assumptions persist for every larger $q$. All feasible regular occupancies at any such $q$ already occur among the cases admitted at the initial $q$, because $N>r$ there. This proves the monotonicity of the restricted expectation directly on the integers.
