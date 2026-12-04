# Odd cycles in modular product graphs force a loop

## Statement

Let \(N,D,D_2,A\) be positive integers. On \(\mathbb Z/N\mathbb Z\), join \(u\) and \(v\) when some residue \(w\) satisfies \((uv)^D=w\) and \(w^{D_2}=-A\). Allow \(u=v\) when checking whether a loop exists. If this relation has no loop, its undirected graph is bipartite. This holds for every positive modulus, including every squarefree modulus.

The original question was posed by joro on MathOverflow. It highlights the case in which \(A\) and \(N\) have a common factor. [MathOverflow 518349](https://mathoverflow.net/questions/518349/non-bipartite-graphs-with-edges-u-v-such-that-uvd-w-0-and-wd-2a-0)

## Proof

Put \(E=DD_2>0\) and \(c=-A\). The witness \(w\) is determined by \(u,v\), so the edge condition is exactly \((uv)^E\equiv c\pmod N\). We will show that any odd closed walk yields a residue \(y\) satisfying \(y^{2E}\equiv c\pmod N\). This residue supplies a loop, with witness \(w=(y^2)^D\).

For \(N=1\) the sole residue has a loop. Now let \(N>1\). Suppose \(x_0,x_1,\ldots,x_{L-1},x_L=x_0\) is a closed walk with \(L\) odd. Choose positive integer representatives for its vertices, using the same representative each time a vertex occurs, and take subscripts modulo \(L\). Fix one prime power \(p^e\) exactly dividing \(N\).

If \(p^e\mid c\), the residue \(y_p=0\pmod{p^e}\) satisfies the required local congruence because \(E>0\).

Otherwise let \(s=v_p(|c|)<e\), and write \(c=p^s c_0\) with \(c_0\) an integer prime to \(p\). Each edge product is congruent to \(c\) modulo \(p^e\), so its valuation is exactly \(s\). Indeed, an integer of the form \(c+kp^e\) is \(p^s(c_0+kp^{e-s})\), whose second factor is prime to \(p\). With \(v_i=v_p(x_i)\), this gives

\[
E(v_i+v_{i+1})=s\qquad(0\leq i<L).
\]

Comparing consecutive equations gives \(v_{i+2}=v_i\). Adding two to an index runs through all residues modulo the odd integer \(L\), so every \(v_i\) equals one value \(v\), with \(2Ev=s\).

Write \(x_i=p^v u_i\). Each \(u_i\) is prime to \(p\). Dividing each edge congruence by \(p^s\) reduces its modulus from \(p^e\) to \(p^{e-s}\), giving

\[
u_i^E u_{i+1}^E\equiv c_0\pmod{p^{e-s}}.
\]

The common factor \(u_{i+1}^E\) in two consecutive equations is a unit modulo \(p^{e-s}\), so \(u_i^E\equiv u_{i+2}^E\). Oddness again gives \(u_0^E\equiv u_1^E\), hence \(u_0^{2E}\equiv c_0\pmod{p^{e-s}}\). Multiplication by \(p^s=p^{2Ev}\) yields \(x_0^{2E}\equiv c\pmod{p^e}\). In this case take \(y_p=x_0\pmod{p^e}\).

The Chinese remainder theorem gives a residue \(y\pmod N\) with these prescribed values at all prime powers exactly dividing \(N\). Its \(2E\)-th power is \(c\) on each factor, hence modulo \(N\). The hypothetical odd closed walk therefore forces a loop. A finite undirected graph is bipartite if and only if it has no odd cycle. This proves the assertion. ∎

The choice of \(0\) on factors dividing \(c\) to their full multiplicity is needed. An individual cycle vertex need not be a loop on such a factor. The Chinese remainder construction allows different local choices to form a single global witness.
