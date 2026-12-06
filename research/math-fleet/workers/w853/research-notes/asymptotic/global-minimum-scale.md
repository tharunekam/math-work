# A uniform lower scale for all band permutations

For every \(n\ge1000\) and every permutation of all positive off-diagonal distance labels, its symmetric scaling satisfies \(n\min_i u_i>.317\). This improves the global capacity comparison, without a small-displacement assumption.

Let \(T=\sum u_i,\ v_i=u_i/T,\ H=\max v_i\). By the symmetric scaling equations, \(\min u_i\ge1/[(n-1)T]\). Each row of the raw matrix \(A\) has sum at least \(\lfloor n^2/4\rfloor\). At the maximum scale this gives \(H\le(n-1)/\lfloor n^2/4\rfloor\le4/n\).

In any row, the positive integer \(n-A_{ij}\) takes every individual value at most twice. Give column \(j\) probability \(v_j\). Its row-complement distribution has cumulative mass at most \(2kH\) through integer \(k\). The quantile at probability \(s\) is therefore at least \(s/(2H)\); integrating from zero to one gives \(\sum_j(n-A_{ij})v_j\ge1/(4H)\). In particular \(\sum A_{ij}v_j\le15n/16\). The scaling equations now give \(\min u_i\ge16/(15nT)\), and hence \(H\le15n/[16\lfloor n^2/4\rfloor]<3.751/n\) for \(n\ge1000\).

The established discrete bilinear rearrangement implies \(n/T^2=v^\mathsf T A v\ge(v^*)^\mathsf T Dv^*\), where \(v^*\) has the same multiset of masses. For any probability vector with maximum mass \(H\), spread each site uniformly over the associated unit interval. Its real-valued distribution function is \(H\)-Lipschitz, so its generalized inverse \(Q\) satisfies \(Q(t)-Q(s)\ge(t-s)/H\) for \(0<s<t<1\) (the continuous distribution function equals the requested probability at the inverse). Independent draws have mean distance at least \(1/(3H)\), from \(\int_0^1\int_0^1 |s-t|\,ds\,dt=1/3\). Spreading the atoms leaves the conditional mean distance unchanged on different sites and adds \(1/3\) on equal sites. Its increase is \(\sum_i v_i^2/3\le H/3\). Thus \(n/T^2\ge(1/H-H)/3\).

Substitute \(H<3.751/n\) to obtain \(T^2\le 3(3.751)/[1-(3.751/n)^2]\). Combining this with \(n\min u_i\ge16/(15T)\) gives the asserted uniform bound. In particular the earlier capacity comparison yields \(\log(\operatorname{cap}A/\operatorname{cap}D)>.317^2 L/n^2\) at positive displacement \(L\).
