# Exact variance under translations of a set of chart phases

Let $G=\mathbb Z/(q^2-1)$, $H=(q+1)G$, and $V=q^2-1$. Let $D,E$ be two relative Bose difference sets having the same forbidden subgroup $H$. This includes all unit dilates and translates of a Bose line, in every characteristic. Set $C(t)=|D\cap(t+E)|$. For a set of phases $S\subseteq G$, put $L=|S|$, $T_S(t)=\sum_{s\in S}C(t+s)$, and $l_j=|S\cap(j+H)|$ for $j\in G/H$. Then

$$
\sum_{t\in G}\left(T_S(t)-\frac{Lq^2}{V}\right)^2
=q^2 L-(q+1)\sum_j l_j^2-\frac{L^2}{V}.
$$

For a consecutive interval of $L$ phases, put $r=L\bmod(q+1)$. The variance sum simplifies to $q^2 L(1-L/V)-r(q+1-r)$. Among sets with $L$ phases this is the maximum. The minimum for $L=q-1$ is attained on one coset of $H$. On such a coset $T_S(t)$ equals $q$ for one class of $t$ modulo $H$ and $q-1$ for each of the other $q$ classes.

To prove the identity, use convolution in the integral group ring of $G$. Denote the indicators of $G,H,\{0\}$ by $J,K,I$, and write $D^{-}(t)=D(-t)$ for reflected indicators. The relative-difference property gives $D*D^{-}=E*E^{-}=qI+J-K$. Since $C=D*E^{-}$ we obtain

$$
C*C^{-}=q^2 I+(q^2+1)J-(q+1)K,
$$

using $J*J=VJ$, $J*K=(q-1)J$, and $K*K=(q-1)K$. Expand $\sum_t T_S(t)^2$ by pairs of phases. There are $L$ diagonal terms, $L^2$ total pairs, and $\sum_j l_j^2$ ordered pairs with difference in $H$. Subtract $L^2 q^4/V$ for the mean. When the phases form an interval, the $l_j$ differ by at most one and therefore minimize the sum of squares at fixed $L$. For $S$ a coset, either Bose line projects injectively to the $q+1$ quotient classes and omits just one. The cross-correlation of these two quotient indicators is $q$ exactly at the relative shift of the omitted classes and $q-1$ elsewhere.

This gives an exact test for proposed phase averaging in constructions. A small variance of the total number of common labels need not imply distinct physical differences in a ruler assembled from the charts.
