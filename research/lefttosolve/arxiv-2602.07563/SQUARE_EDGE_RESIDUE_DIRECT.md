# Direct evaluation of the limiting square-edge endpoint

The infinite recurrence itself gives \(H(1)=-e^{-2}\), independently of the finite square residue. For each fixed \(s\ge2,d\ge1\), coefficientwise convergence and the uniform bound \((6/(s-1))^d/d!\) imply convergence of the individual functions on the closed unit disk by Cauchy's estimate. The same holds for each regularized final-row function \(h_d=(1-t)p_{1,d}\). Its bound \(8\,6^d/d!\) permits termwise evaluation of \(H=\sum_{d\ge0}h_d\) at \(t=1\).

Write \(y_s=p_{s,1}(1)\), for \(s\ge2\). Passing to the limit in the recurrence gives
\[
 (s-1)y_s=-y_{s+1}-1.
\]
Iterate this equality from \(s=2\). After \(J\) substitutions,
\[
 y_2=\sum_{j=1}^{J}\frac{(-1)^j}{j!}+\frac{(-1)^J}{J!}y_{J+2}.
\]
Since \(|y_{J+2}|\le6/(J+1)\), the remainder vanishes and \(1+y_2=e^{-1}\). The first regularized final-row value is \(h_1(1)=-(1+y_2)=-e^{-1}\). Its next values obey \((d-1)h_d(1)=-h_{d-1}(1)\) for every \(d\ge2\). With \(h_0(1)=0\),
\[
 H(1)=-e^{-1}\sum_{j=0}^{\infty}\frac{(-1)^j}{j!}=-e^{-2}.
\]
The two exponential factors arise separately from the first column and the last row of the limiting array.
