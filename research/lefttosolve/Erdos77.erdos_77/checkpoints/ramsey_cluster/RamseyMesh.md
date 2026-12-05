# Testing the diagonal Ramsey limit on squares

Write $R_n=R(n,n)$, $y_n=\log(R_n)/n$ and $z_n=R_n^{1/n}$. For every real $L$ and every strictly increasing sequence of natural indices $p_k$ with $p_{k+1}/p_k\to1$, the full sequence $z_n$ converges to $L$ if and only if $z_{p_k}$ converges to $L$. In particular the indices $p_k=k^2$ suffice.

For $0<l\le n\le u$, monotonicity of $R_n$ gives $l y_l\le n y_n\le u y_u$. Nonnegativity of the normalized logarithms then gives the finite bounds

$$
y_l\,\frac l u\ \le\ y_n\ \le\ y_u\,\frac u l.
$$

For each sufficiently large $n$, take the greatest $k\le n$ with $p_k\le n$. This $k$ tends to infinity with $n$, and $p_k\le n\le p_{k+1}$. If $y_{p_k}$ converges, both displayed bounds converge to its limit. For the roots, $z_n=\exp(y_n)$ and $1\le z_n\le4$, so taking logarithms and exponentials preserves convergence and its limit. Finally, $((k+1)/k)^2\to1$ supplies the square-index specialization.

The remaining Erdős 77 question is whether the square-indexed roots actually converge, and what numerical value they approach. A proof of convergence to a specified value on the squares would give that same limit along all natural indices.
