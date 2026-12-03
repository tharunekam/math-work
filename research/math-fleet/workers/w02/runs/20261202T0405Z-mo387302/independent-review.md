# Independent mathematical review of the matrix counterexample

This review was performed by a separately tasked AI agent. It is an audit of the written mathematical argument; external community review and Lean kernel verification remain outstanding.

Reviewed on 2 December 2026. The reviewed manuscript **counterexample.md** has SHA-256 **eecd2e022bdefacf78f7316d050a55e1f491733b6f03e31091f3cf65297566fe**. Its accompanying numerical check **verify_construction.py** has SHA-256 **801fb4f98fceb01b22a5e44a5f93f4e7d27bed225355f35f15761774a94e1036**. This review evaluates the all-dimension symbolic argument. The lower bound it proves is independent of the numerical check.

**Verdict.** The manuscript disproves the proposed uniform logarithmic spectral norm bound for real matrices in the original question and in its registered Lean statement. The scalar indices of the two coordinates at each node are adjacent. With that order, the constructed matrices satisfy every triangularity and normalization hypothesis at dimension $2N$. This is a written mathematical review. A project Lean verdict requires its own proof file and checker run. [Original question](https://mathoverflow.net/questions/387302) · [Statement registration](https://github.com/lefttosolve2/open-math-agents/pull/122634)

## Independent check of the moving triangular factors

Write $R(t)$ for the counterclockwise rotation in two dimensions, $\beta=\arctan(a/s)$, $r=(s^2+a^2)^{1/2}$, $P=R(\beta/2)$, and $O=KP/r=R(-\beta/2)$. Direct multiplication gives $K^{-1}D=P\,\mathrm{diag}(1,-1)P^T/r$. Write $E$ for the interleaved channel matrix whose diagonal channels are the unit-lower factors $\ell_+,\ell_-$ of $I\pm H/r$. Every two-by-two matrix in the following display acts simultaneously at each node.

The product $OEO^T$ is block unit lower. The complementary block upper factor of $M$ has diagonal blocks proportional to $K/r$. Indeed, its two scalar channel pivots agree, since their matrices are transposes and successive leading principal determinants determine every pivot. Positive real parts ensure that the principal matrices are invertible. To recover the ordinary scalar unit-lower factor one must include
$$
  C_0(s)=\begin{pmatrix}1&0\\-a/s&1\end{pmatrix},
  \qquad F(s)=OEO^T C_0(s).
$$
Multiplication of the complementary factor on the left by $C_0^{-1}$ makes its diagonal blocks upper triangular. The scalar factors are differentiable for $s>0$ by the elimination formulas. For $M=FU_0$ put $L=F'F^{-1}$ and $U=U_0^{-1}U_0'$ at $s=1$. Differentiating gives $LM+MU=I$. The constant unit diagonal of $F$ makes $L$ strictly lower triangular.

Set $\Omega=O^TO'$. Differentiating the displayed $F$ and conjugating gives
$$
 O^TLO=\Omega+E'E^{-1}
             +E\bigl(O^TC_0'C_0^{-1}O-\Omega\bigr)E^{-1}.
$$
The block from channel one to channel two is consequently
$$
 \Omega_{21}I+
 \bigl((a/s^2)\cos^2(\beta/2)-\Omega_{21}\bigr)\ell_-\ell_+^{-1}.
$$
Here $C_0'C_0^{-1}=(a/s^2)e_2e_1^T$. At $a=3/4,s=1$, $\Omega_{21}=-\beta'/2=6/25$ and $\cos^2(\beta/2)=9/10$. The coefficient of the ordered quotient is $27/40-6/25=87/200$, agreeing with the manuscript's second derivation. Orthogonal conjugation preserves the operator norm. Compression between the two channels can only decrease it.

## Independent check of the norm estimates

The Toeplitz matrix $B=\sum b_jS^j$ has lower diagonal coefficient $b_j$ from the series $(1-z)^{-1/4}$. Fourier orthogonality in the regularized symbol $(1-\rho e^{it})^{-1/4}$ against the squared modulus of a trigonometric polynomial gives exactly the finite quadratic form in the manuscript. Its real part is uniformly bounded below by $2^{-1/4}\cos(\pi/8)$ times the squared vector norm. Its imaginary part in absolute value is at most $\tan(\pi/8)$ times the real part. Taking the finite-coefficient limit $\rho\uparrow1$ proves positive definiteness and the claimed operator bound for the normalized skew part. For the latter use the Hermitian norm characterization after multiplication by $i$. The positive Fourier sign and the lower shift are consistent: the term indexed by $j$ is $\sum_k \overline{x_{k+j}}x_k$.

With $T=(\operatorname{chol} G)^{-1}$ in the lower Cholesky convention, $TGT^T=I$. Writing $d=\mathrm{diag}(T)$, the unit-lower factors of $I+A_0$ and $I-A_0$ are $Td^{-1}$ and $TBd^{-1}$, respectively. Hence $\ell_-\ell_+^{-1}=TBT^{-1}$. Put $J_0=G^{-1/2}(B-B^T)G^{-1/2}/2$. Conjugation by the orthogonal matrix $TG^{1/2}$ identifies the quotient with $(I+J_0)G$. For real skew $J_0$, $\|(I+J_0)v\|^2=\|v\|^2+\|J_0v\|^2$. Applying this to $Gv$ proves that the spectral norm of the quotient is at least $\|G\|$.

The Rayleigh quotient on the normalized all-ones vector gives $\sum_{j=0}^{N-1}(1-j/N)b_j$. Keeping the first $\lfloor N/2\rfloor+1$ terms yields at least one half of their sum. The sum through $m$ equals $\prod_{j=1}^m(1+1/(4j))$. Concavity of the fourth root bounds it below by $(m+1)^{1/4}$. Finally the Kronecker summands of $A$ anticommute and are skew, so $A^TA=a^2 I+H^TH\otimes I_2$, giving $\|A\|^2=a^2+\|H\|^2<61/64$. These estimates give the asserted lower growth of $\|L\|$. Since $N^{1/4}/\log(2N)\to\infty$, the family contradicts every proposed absolute constant. I found no mathematical or source-fidelity gap.
