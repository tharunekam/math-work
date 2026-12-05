# Residue classes of a set with square-root fluctuations in its logarithmic sum counts

Suppose $a>0$ and the ordered sum counts of $A\subseteq\mathbb N_0$ satisfy
\[
r_A(n)=a\log(n+1)+O(\sqrt{\log(n+2)}).
\]
For fixed real $0\le u<v$, write $C_N(B,q)=\#\{n\in A:uN\le n<vN,\ n\bmod q\in B\}$, and $H_N=2\sqrt{a/\pi}(\sqrt v-\sqrt u)\sqrt{N\log N}$. For any positive integer-valued $Q(N)$ the following implications hold:
\[
\begin{aligned}
 Q(N)^3=o(\log N)&\ \Longrightarrow\
 \sup_{q\le Q(N),\,j\bmod q}|q C_N(\{j\},q)/H_N-1|\longrightarrow0,\\
 Q(N)=o(\log N)&\ \Longrightarrow\
 \sup_{q\le Q(N),\,B\subseteq\mathbb Z/q\mathbb Z}
 |C_N(B,q)/H_N-|B|/q|\longrightarrow0 .
\end{aligned}
\]

## Exponential weights on residue classes

Let $s\downarrow0$ and $L=\log(1/s)$. Define $A_j=\sum_{n\in A,\ n\equiv j\ (q)}e^{-sn}$, $M=\sum_j A_j$, and $R_j=\sum_{n\equiv j\ (q)}r_A(n)e^{-sn}$. Thus $R=A*A$ by cyclic convolution, and $M^2=\sum_j R_j\sim aL/s$.

For $q\le L$ and all $j$, one has
\[
 R_j=\frac{a}{q}\sum_{n\ge0}\log(n+1)e^{-sn}
       +O\!\left(\frac{\sqrt L}{qs}\right).
\]
Here is an elementary justification of the uniform error. For any nonnegative unimodal sequence $h_n$ tending to zero, the difference between its sum over one class and $q^{-1}\sum_n h_n$ has magnitude at most $2\max_n h_n$, by summation by parts and the bound one on the partial sums of $1_{n\equiv j}-1/q$. Apply this to $h_n=\log(n+1)e^{-sn}$ and $h_n=\sqrt{\log(n+2)}e^{-sn}$. Their unimodality follows from monotonic decrease of the logarithmic derivatives away from zero. The maxima are $O(L)$ and $O(\sqrt L)$, by splitting at $n=1/s$ and using $\log x\le x$ beyond the split. The complete sums are $(L+O(1))/s$ and $O(\sqrt L/s)$, respectively, by the geometric logarithmic moment estimate and Cauchy–Schwarz. Since $q\le L$, the $O(L)$ variation error is absorbed for small $s$. Finite initial rows are included by increasing the constant in the original hypothesis.

Put $p_j=A_j/M$ and $d_j=(p*p)_j-1/q$. Subtracting the mean of the preceding estimate gives $\max_j |d_j|=O(1/(q\sqrt L))$. Write $b_h=\sum_j p_jp_{j+h}$. Then
\[
 \sum_h (b_h-1/q)^2 = \sum_j d_j^2
\]
by the finite cyclic convolution energy identity (or Parseval and $|\widehat{p*p}|=|\widehat b|$). Since $b_0-1/q=\sum_j(p_j-1/q)^2$, the zero term on the left gives
\[
 \sum_j(p_j-1/q)^2 \le \|d\|_2=O\!\left(\frac{1}{\sqrt{qL}}\right).
\]
Taking, respectively, a single coordinate and a sum over $B$ gives
\[
 \max_j|qp_j-1|=O(q^{3/4}L^{-1/4}),\qquad
 \max_B\left|\sum_{j\in B}p_j-|B|/q\right|=O(q^{1/4}L^{-1/4}).
\]

## Passage to intervals of integers

For the first assertion, choose any $N\to\infty$, $q\le Q(N)$ and any classes $j=j_N$. Consider the positive measures assigning mass $q/\sqrt{aN\log N}$ at $n/N$ for $n\in A$ in the chosen class. For each fixed $\lambda>0$, taking $s=\lambda/N$ in the first coordinate estimate shows that their Laplace transforms tend to $\lambda^{-1/2}$. Here the mass asymptotic gives $M/\sqrt{aN\log N}\to\lambda^{-1/2}$, and the bound on $Q(N)$ makes the coordinate error tend to zero. The limiting measure is $\pi^{-1/2}x^{-1/2}\,dx$ on $x>0$.

For clarity, Laplace convergence in this argument implies convergence of the masses on $[u,v)$. Weight each measure by $e^{-x}$ and carry it to $[0,1]$ under $x\mapsto e^{-x}$. Its moments of every nonnegative integer order converge, including order zero, by the transforms at the positive integers. Polynomial approximation on the compact interval then gives weak convergence of these finite measures. Restriction to $[u,v)$ and removal of the weight follow since the limiting measure has no endpoint atoms and $e^x$ is bounded on the interval. Its interval mass is $2(\sqrt v-\sqrt u)/\sqrt\pi$.

For the second assertion choose arbitrary sets $B_N$ of classes and take any subsequence on which $|B_N|/q\to\alpha$. Omit the factor $q$ in the measures and restrict to $B_N$. The estimate for sums over $B$ gives limiting transforms $\alpha\lambda^{-1/2}$ and the same interval argument gives $\alpha$ times the preceding mass. Every sequence of fractions $|B_N|/q$ has a convergent subsequence. These sequential arguments prove both uniform suprema.

This gives necessary residue distribution for the specified rate of approximation. Mere convergence of $r_A(n)/\log n$ imposes no such specified rate in this argument.
