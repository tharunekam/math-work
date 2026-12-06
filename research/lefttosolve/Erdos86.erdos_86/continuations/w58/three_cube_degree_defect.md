# A three-cube inequality for degrees and square counts

Let $H$ be any square-free subgraph of $Q_n$, $n\ge3$. Write $s=D/n$ for the fraction of retained directions at a uniformly sampled vertex and $p=\mathbb E s$. Let $f_k$ be the fraction of coordinate squares containing $k$ retained edges, and $v=f_0$. Then
$$
\frac72 f_1+7f_2\ \ge\
\frac{n^2}{(n-1)(n-2)}
\left[p+\mathbb E\,s(3s-2)^2
  -\frac3n(p+\mathbb E s^2)+\frac{4p}{n^2}\right].                \tag{1}
$$
This quantifies the one- and two-edge faces forced by a nonzero density. The proof allows arbitrary direction rows.

On a coordinate three-cube write $F_k$ for its number of $k$-edge faces and $N_k$ for its number of vertices of degree $k$ inside that three-cube. The finite input is
$$
5N_1+6N_3\le 2N_2+14F_1+28F_2.                                    \tag{2}
$$
The accompanying code constructs each of the 12 edge slots from its two endpoints, counts the stars and six squares, and checks (2) on all 2,902 square-free assignments. There are 76 different joint histogram types, and equality holds on 81 assignments in five types. The two coefficients on the right are separately necessary with the left side and the $N_2$ coefficient fixed. The types $(F_1,F_2;N_1,N_2,N_3)=(1,0;2,4,2)$ and $(0,1;4,2,2)$ witness respectively $14$ and $28$.

Choose a uniformly random three-face and one of its eight corners uniformly. Its corner is uniform on the host and its axes are a uniform triple. Conditional on the ambient degree $D$, the restricted corner degree $K$ is hypergeometric. Six times the unnormalized expectation of $5\,1_{K=1}-2\,1_{K=2}+6\,1_{K=3}$, before division by $\binom n3$, is
$$
\begin{aligned}
&15D(n-D)(n-D-1)-6D(D-1)(n-D)+6D(D-1)(D-2)\\
&=D[3n^2+3(3D-2n)^2-9(n+D)+12].
\end{aligned}
$$
Use the expectation at the eight corners on the left of (2) and $6(14f_1+28f_2)$ on the right. Dividing gives (1).

In a limiting square histogram put $a=f_{2,\mathrm{adjacent}}$ and $b=f_{2,\mathrm{parallel}}$. The probability of two incident retained edges at a uniform square corner is $(a+2f_3)/4$, equal to $\mathbb E[D(D-1)/(n(n-1))]$. Therefore along any sequence with convergent histograms the second moment of $s$ tends to $c=(a+2f_3)/4$. For $p>0$, Cauchy--Schwarz gives $\mathbb E s(3s-2)^2\ge(3\mathbb E s^2-2p)^2/p$. Since $4p=f_1+2a+2b+3f_3$, (1) gives the constraint purely on limiting square counts
$$
\frac72 f_1+7(a+b)\ge p+\frac{(2f_1+a+4b)^2}{16p}.               \tag{3}
$$
In particular $2f_1+f_2\ge p/7$. The identity $3(1-v)-4p=2f_1+f_2$ then gives $v\le1-29p/21$. Also $f_1\ge2p/7-2f_2$, so $v\le1-32p/21+f_2$. At $p=1/2$ with vanishing two-edge frequency this last necessary condition reads $v\le5/21$. Positive vacancy remains compatible with these necessary conditions.

Run **three_cube_degree_defect.js** and compare its stdout to **three_cube_degree_defect.json**. The exact averaging polynomial was also checked for every degree in dimensions 3 through 100. The Lean candidate **ThreeCubeDegreeDefect.lean** encodes the twelve-slot inequality and the scalar polynomial identity. The transfer from random three-faces to (1) is the counting argument above.
