# A condition on every eventually periodic nine-row signing

Use multiplicities starting at zero. Suppose all nine sign sequences are eventually periodic, with arbitrary preperiods, and their product is flat. Choose a common weighted period $H$ divisible by all nine weights and all weighted tail periods. The period can also be chosen divisible by $10080$. Put $Z=1-X^H$ and $D=\prod_{i=1}^9(1-X^i)$.

Write the $i$th input as $A_i(X)/Z$, with $A_i$ an integer polynomial. The product has only roots of $Z$ as possible poles. Each pole has order at most one because the coefficients are bounded: along the radius toward a unit-circle pole the absolute value of the power series is at most $(1-r)^{-1}$. Since $Z$ has simple complex roots and unit leading coefficient,
$$\prod_i A_i=Z^8 U,\qquad U\in\mathbf Z[X].$$
This allows any finite initial transient.

Let $B_i$ be the negative-sign indicator polynomial of the periodic tail extended back to index zero and written on its weight-$i$ progression through one weighted $H$-block. Then
$$ A_i=Z/(1-X^i)-2B'_i,\qquad B'_i\equiv B_i\pmod Z.$$
Indeed extending the tail back changes the signed input by an integer polynomial with even coefficients. Define $u_i=(1-X^i)B'_i$. Multiplying by $D$ gives $\prod_i(Z-2u_i)=Z^8DU$. For each $2\le j\le9$, reduce modulo $2^{j+1}$ and divide by the monic-up-to-sign factor $Z^{9-j}$. Next reduce modulo $Z$. Only the term $(-2)^j e_j(u_1,\ldots,u_9)$ remains on the left and the right side vanishes. The quotient by $Z$ has a free monomial basis over $\mathbf Z/2^{j+1}$, so all $e_j$ vanish in $\mathbf F_2[X]/(1+X^H)$. Since $B'_i$ and $B_i$ represent the same class, the statement depends only on the actual periodic tails.

Write $S=\sum u_i$. In this ring
$$\prod_{i=1}^9(t+u_i)=t^8(t+S).$$
Set $q=2^{v_2(H)}$. At each root $\omega$ of order dividing the odd part of $H$ work in $\overline{\mathbf F}_2[z]/z^q$, $z=X-\omega$. At most one $u_i$ has vanishing order below $\lceil q/9\rceil$. For if $r=\min_i v_i<q/9$, divide each $j$th elementary-symmetric relation by $z^{jr}$ and reduce modulo $z$. The resulting factorization $t^8(t+s)$ has exactly one nonzero root counted with multiplicity. Thus exactly one leading coefficient is nonzero and $v(S)=r$. For another nonzero $u_\ell$, substitution of $t=u_\ell$ gives $u_\ell^8(u_\ell+S)=0$, hence $8v_\ell+r\ge q$ and $v_\ell\ge\lceil q/9\rceil$.

At $H=10080$ the threshold is four: through the first four local coefficients at each odd frequency, at most one weighted negative-sign difference polynomial contributes. This is a necessary condition, including for input periods larger than the output's smallest period.
