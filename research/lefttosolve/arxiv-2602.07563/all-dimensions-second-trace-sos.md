# An exact covariance decomposition for the second power trace in every dimension

For the original Wästlund death queue, let \(X_i\) be the integral of its live population during stage \(i\), before multiplying by the stage's cost weight. Write \(s_i=m-i\), \(1\le i\le k\le m\), and
$$
 L_i=\sum_{r=s_i+1}^{m}\frac1r,\quad
 M_i=\sum_{r=s_i+1}^{m}\frac1{r^2},\quad
 G_i=\frac{L_i}{s_i+1}-M_i,\quad
 V_i=L_i^2-\frac{2L_i}{s_i+1}+2M_i,\quad
 B_i=\sum_{h=1}^{i}\frac{h^2}{(s_i+h)^2}.
$$
The entire covariance matrix has the explicit entries
$$
 \operatorname{Var}(X_i)=V_i,\qquad
 \operatorname{Cov}(X_i,X_j)=-G_i\quad(i<j).
 \tag{1}
$$
In particular all pairs of different stage rewards are nonpositively correlated. For **arbitrary real stage weights** \(w_1,\ldots,w_k\), put \(Y=\sum_iw_i X_i\). With \(G_0=0\), the following is a sum of squares:
$$
 \boxed{\displaystyle
 \sum_{i=1}^k w_i^2 B_i-\operatorname{Var}Y
 =\sum_{i=1}^k (B_i-V_i-G_i)w_i^2
  +\sum_{j=1}^k(G_j-G_{j-1})
       \left(\sum_{i=j}^k w_i\right)^2 .}
 \tag{2}
$$
All displayed coefficients are nonnegative, and \(G_j-G_{j-1}>0\) for \(j\ge2\). Thus the left side is strictly positive whenever at least one weight after the first stage is nonzero. For the actual matching weights \(w_i=mn/[k(n-k+i)]\), this is precisely \(\operatorname{Tr}(C_{\rm num}^2)>0\) in all \(m,n\ge k\ge2\). For \(k=1\) it vanishes. No finite-size calculation or asymptotic cutoff enters the proof.

## The birth survival calculation

At positive stage rate \(s=m-i\) the stage lasts a common \(T\sim\operatorname{Exp}(s)\), independent of all residual lifetimes. At the infinite terminal stage \(s=0\) take \(T=\infty\). Each new particle is born at a stage with rate \(a\in\{s,\ldots,m-1\}\), one per such stage. Its probability to survive to the start of the rate-\(s\) stage is \((s+1)/(a+1)\). For two particular births \(a>b\ge s\), both survive with probability
$$
 \frac{b+1}{a+1}\prod_{t=s+1}^{b}\frac t{t+2}
 =\frac{(s+1)(s+2)}{(a+1)(b+2)} .
$$
Let \(Q\) be the entry population, \(f=E Q\) and \(g=E[Q(Q-1)]\). Abbreviate \(L=L_i,M=M_i,h_0=1/(s+1)\). Summing the single probabilities yields \(f=(s+1)L\). In the pair sum the substitution \(x=b+2,\ y=a+1\) gives \(s+2\le x\le y\le m\). Hence
$$
 \frac{g}{(s+1)(s+2)}
 =2\sum_{s+2\le x\le y\le m}\frac1{xy}
 =(L-h_0)^2+M-h_0^2=L^2-2h_0L+M .
 \tag{3}
$$
This includes \(i=1\) and \(s=0\).

Within the stage each live particle contributes \(\min(E,T)\) for an independent unit exponential \(E\). Its mean is \(1/(s+1)\) and second moment is \(2/(s+1)^2\). The expectation of the product from two distinct particles is \(E(1-e^{-T})^2=2/[(s+1)(s+2)]\) by conditioning on \(T\). These formulas include \(T=\infty\). It follows that \(E X_i=L\), and
$$
 \operatorname{Var} X_i
 =\frac{2f}{(s+1)^2}+\frac{2g}{(s+1)(s+2)}-L^2
 =L^2-2h_0L+2M .
$$

For \(i<j\), the earlier stage has \(s\ge1\). Let \(Z\) be its ending survivors before the fresh particle enters the next stage. At fixed entry count \(Q=q\), a particle's own reward and survival indicator have covariance zero. Indeed \(E[T e^{-T}]=s/(s+1)^2\), equal to their mean product. For distinct particles the covariance of one reward and the other's survival equals \(-\operatorname{Var}(e^{-T})=-s/[(s+1)^2(s+2)]\), by conditioning on \(T\). Their conditional means given \(Q=q\) sum to \(q/(s+1)\) for the reward and \(sq/(s+1)\) for the survivor count. Therefore
$$
 \operatorname{Cov}(X_i,Z)
 =\frac{s}{(s+1)^2}\left[\operatorname{Var}Q-\frac g{s+2}\right]
 =s\left(M-\frac L{s+1}\right),
$$
where (3) and \(\operatorname{Var}Q=g+f-f^2\) give the last step. From the next stage on, each of these survivors contributes expected reward exactly \(1/s\) to *any* specified later stage of rate \(t\). Its survival probability to that stage is \((t+1)/s\) and its expected contribution on arrival is \(1/(t+1)\). The death process is Markov at the stage boundary, so \(E[X_j\mid\text{history through stage }i]=Z/s+\text{constant}\). This proves the off-diagonal formula in (1), including a later infinite terminal stage.

## The nonnegative coefficients

The initial \(G_1=0\). Between stages \(i\) and \(i+1\) with \(s=m-i\ge1\), the next tails equal \(L+1/s,\ M+1/s^2\). Consequently
$$
 G_{i+1}-G_i=L/[s(s+1)]>0 .
$$
It remains to bound \(B_i-V_i-G_i\). For this scalar comparison hold a nonnegative integer \(s\) fixed, set \(m=s+i\), and increase \(i\) from one. At \(i=1\), \(G_i=0\) and \(B_i=V_i=1/(s+1)^2\). At \(i\ge2\), writing \(r=s+i\), the increment of \(B_i-V_i\) in this fixed-\(s\) comparison is
$$
 \frac{i^2-3-2r\sum_{x=s+2}^{r-1}1/x}{r^2}
 \ge\frac{2i-3}{r^2}.
$$
Indeed \(r/x\le(s+i)/(s+2)\le i/2\) and the sum has \(i-2\) terms. The increment of \(G_i=L/(s+1)-M\) under this same comparison is \((i-1)/[(s+1)r^2]\), at most \((2i-3)/r^2\). Induction gives \(B_i-V_i-G_i\ge0\) for every pair \((s,i)\).

Now the matrix of the pole-square budget minus (1) has diagonal \(B_i-V_i\) and off-diagonal \(G_{\min(i,j)}\). The kernel \(G_{\min(i,j)}=\sum_{\ell\le\min(i,j)}(G_\ell-G_{\ell-1})\) factors exactly as the second sum in (2). Its nullspace consists precisely of weights vanishing on all stages \(i\ge2\): if \(t\ge2\) is the last nonzero weight, the term \(j=t\) is strictly positive. This proves (2).

For matching costs \(w_i h/(s_i+h)\) are exactly the dimensionless poles indexed by positive populations \(h\), and the numerator trace identity at order two subtracts the variance of \(Y\). A signed-weight profile also has the corresponding pole-square versus variance inequality directly from (2). This order-two result leaves the higher power traces and the conjectured disk open.
