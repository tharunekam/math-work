# The mixed-radix obstruction also has modified Fourier dimension zero

Let $D^*$ be the compact set in Lacunary.md. Its radices are
$b_n=8+\lceil\log(n+2)\rceil$, its denominators are
$M_n=\prod_{i=1}^n b_i$, and every allowed digit lies between $1$ and
$b_n-2$. The following fact strengthens the same construction, without
altering its finite-translate intersection property.

**Proposition.** If a Borel probability measure $\mu$ on the real line
satisfies $|\widehat\mu(\xi)|\le C(1+|\xi|)^{-\beta}$ for some $\beta>0$,
then $\mu(D^*)=0$. Consequently $D^*$ has modified Fourier dimension zero.
This statement is about the additive coordinate of the model parameter set.
The exponential map on log-scales preserves the Hausdorff-gauge conclusion
locally, but Fourier dimension is coordinate dependent.

**Proof.** Fix a smooth function $0\le\psi\le1$ compactly supported in
$(0,1)$ with positive integral $c$. Periodize $x\mapsto\psi(Bx)$ with
period one for each integer $B\ge2$; call the resulting periodic function
$f_B$. Its Fourier coefficients are $B^{-1}\widehat\psi(k/B)$, so
their zero mode is $c/B$ and there is an absolute constant $C_0$,
depending on the bump, such that

$$
\sum_{k\in\mathbb Z}|\widehat f_B(k)|\le C_0,\qquad
\sum_{|k|>L}|\widehat f_B(k)|\le C_0B/L\quad (L\ge B).
$$

Both estimates follow from $|\widehat\psi(t)|\le C_1(1+|t|)^{-2}$.
For $j\ge1$ put $n_j=2^j$, $T_j=M_{n_j}$, $B_j=b_{n_j+1}$ and
$X_j(x)=f_{B_j}(T_jx)$. For $x\in D^*$ the fractional part of $T_jx$
has first digit at least $1$ at radix $B_j$, so $X_j(x)=0$ for every $j$.
Fourier decay and the uniform absolute coefficient sum give

$$
\int X_j\,d\mu=c/B_j+O(T_j^{-\beta}).
$$

As $B_j$ is comparable to $j+1$, the expected partial sum
$s_N=\int\sum_{j=1}^N X_j\,d\mu$ grows comparably to $\log(N+1)$.

For $i<j$, take the Fourier expansion of $X_iX_j$ and first separate
the zero Fourier index of the $j$th factor. This contributes exactly
$(c/B_j)\int X_i\,d\mu$. In the remaining terms write $k$ for the index
of the $i$th factor and $l\ne0$ for that of the $j$th factor. For
$|k|\le T_j/(2T_i)$ the frequency $kT_i+lT_j$ has absolute value at least
$T_j/2$. Their total contribution is $O(T_j^{-\beta})$. The other terms
contribute $O(B_iT_i/T_j)$ by the coefficient-tail bound (the finitely
many small indices may be absorbed in the constant). Hence

$$
|\operatorname{Cov}_\mu(X_i,X_j)|
  \le C_2(T_j^{-\beta}+B_iT_i/T_j).
$$

The double sum of these bounds is finite: $T_j\ge8^{2^j}$, and
$T_{j-1}/T_j\le8^{-2^{j-1}}$, whereas $B_i=O(j)$ for $i<j$.
Since $0\le X_j\le1$, the sum of individual variances is at most $s_N$.
The variance of $\sum_{j\le N}X_j$ is consequently at most $s_N+O(1)$.
On $D^*$ the sum vanishes, so Chebyshev gives

$$
\mu(D^*)\le(s_N+O(1))/s_N^2\longrightarrow0.
$$

Modified Fourier dimension takes a supremum over measures assigning
positive mass to the set; the estimate rules out every positive polynomial
decay exponent for such a measure. Combined with the digit-carry proof,
this gives a compact set with modified Fourier dimension zero and all the
stated gauge measures zero whose finite nearby translates always overlap.
It demonstrates that these properties **in the coordinate in which they
are asserted** do not imply empty finite near-identity translation
intersections. It does not represent the compact set as the genuine
exceptional parameter set of an Erdős 120 instance.

[Exceptional parameters in the Erdős similarity problem, Kulkarni and Mora Cuéllar (2026)](https://arxiv.org/abs/2611.15734)
