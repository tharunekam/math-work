# Independent holding times common to multiple prefixes

Write $Z_i$ for the integrated population through stage $i$ without the stage reward weights.

**Boundary identity.** For every choice $1=i_1\le i_2\le\cdots\le i_r\le k$,
$$
 \kappa(Z_{i_1},\dots,Z_{i_r})=(r-1)!/m^r>0 .
$$
During the first stage the initial customer dies at rate one and the horizon rings at rate $m-1$. The first event time $S$ is $\operatorname{Exp}(m)$, independent of the event identity and all subsequent residual clocks. If the customer dies first, no further reward accrues at stage 1. Thus $Z_1=S$ in both alternatives, and every $Z_i$ is $S$ plus an independent-of-$S$ remainder. The joint log transform is $-\log(1-\sum_{i=1}^k x_i/m)$ plus a function independent of $x_1$. Differentiating proves the identity, including repeated indices. The case $m=k=1$ directly gives the same formula.

**Decomposition at all stages.** There exist independent variables $S_i\sim\operatorname{Exp}(m-i+1)$ and a remaining random vector $(H_1,\ldots,H_k)$ independent of the whole family $(S_i)$, with
$$
 (Z_\ell)_{\ell\le k}\overset d=
 \left(\sum_{i\le\ell}S_i+H_\ell\right)_{\ell\le k}.
$$
Indeed, condition on the discrete event path. At entry to any stage $i$ the population is $j\ge1$ and the first integrated-population holding time is exponential with mean $b=j/(m-i+j)\ge a=1/(m-i+1)$. Conditionally all reward holding times are independent. Whenever $b\ge a$, an exponential reward of mean $b$ splits as an independent exponential of mean $a$ plus a variable that vanishes with probability $a/b$ and otherwise is exponential of mean $b$. This is the identity
$$
 (1-bt)^{-1}=(1-at)^{-1}
 \left[\frac ab+\left(1-\frac ab\right)(1-bt)^{-1}\right].
$$
For $i=m$ the same argument is valid for its positive initial population, for which $a=b=1$; the eventual zero-population state accrues zero reward. Perform the decomposition independently conditional on the path, choosing the $S_i$ independently of that path and of all remaining variables. This proves the claim. Its residual vector still requires cumulant control; independent summands supply a positive term $(r-1)!\sum_{i\le\min i_j}(m-i+1)^{-r}$ for each joint cumulant.
