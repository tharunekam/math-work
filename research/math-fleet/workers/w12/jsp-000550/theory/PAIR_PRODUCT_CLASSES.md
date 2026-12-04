# Products of two distinct terms have disjoint square classes across the blocks

**Length-five conclusion.** In a disjoint length-five collision, the ten unweighted two-term products from the lower interval and the ten from the upper interval would have disjoint sets of squarefree parts. Thus all 100 cross-comparisons fail to give a square. This differs from the weighted single-term restriction. It supplies a further condition on a full-support collision and does not prove that such a collision cannot exist.

Take two distinct lower terms $A<B$ and two upper terms $C<D$. Use integer centers $x=n+3,y=m+3$. Write $h=B-A$, $l=D-C$, $u=A+B$, $v=C+D$. The gaps $h,l$ range from 1 to 4. Suppose $ABCD$ is a square. Set
$$
 \lambda=\frac{u+2\sqrt{AB}}h,\qquad
 \mu=\frac{v+2\sqrt{CD}}l,\qquad R=\mu/\lambda .
$$
The inverses of $\lambda,\mu$ are given by changing the respective plus signs to minus signs, since $u^2-4AB=h^2$ and $v^2-4CD=l^2$. Multiplying and adding gives the exact integer
$$
 z=hl(R+R^{-1})=2uv-8\sqrt{ABCD}.
$$

For $x\ge100$ one has $|u-2x|\le3$. Because
$0<u-\sqrt{u^2-h^2}=h^2/(u+\sqrt{u^2-h^2})\le16/(2x-3)$, this gives $|h\lambda-4x|\le7$. Likewise $|l\mu-4y|\le7$. Using $y/x<2$ gives
$$
 |R-(h/l)y/x|\le (h/l)\frac{7(x+y)}{x(4x-7)}\le28/x.
$$
The original product relation gives $|\alpha-y/x|<6/x$, where $\alpha=(b/a)^{1/5}\in(1,2)$. Thus for $\beta=(h/l)\alpha\ge1/4$, $|R-\beta|<52/x$. For $x\ge1000$ we have $R>1/8$, so
$$
 |R+R^{-1}-\beta-\beta^{-1}|
 \le |R-\beta|(1+1/(R\beta))<2000/x .
$$
It follows that $|z-h^2\alpha-l^2/\alpha|<32000/x$. For $x\ge32000$ this gives $0<z<49$ because $h^2\alpha+l^2/\alpha\le48$.

Consider $f(T)=h^2T^2-zT+l^2$. Since $\alpha$ has degree five, $f(\alpha)\ne0$. The nonzero algebraic integer $a^2 f(\alpha)$ and all its conjugates have absolute value below $9(16\cdot4+49\cdot2+16)<2000$. The nonzero integral norm therefore implies $|f(\alpha)|>1/(9\cdot2000^4)>10^{-15}$. But multiplying the trace error by $\alpha<2$ gives $|f(\alpha)|<64000/x$. Hence $x<10^{20}$. This covers also $x<32000$. The exhaustive search at reduced denominator $q\le10^{500}$ is already more than sufficient to reject this entire finite range, since $q\le x$.

The same argument gives a fixed-length, effective general statement. If $\alpha=(b/a)^{1/k}$ has algebraic degree greater than two, any increasing integral product-equation solution having equal square classes for two-term subproducts in opposite blocks has an effective upper bound on its center. The real norm-one quotient tends to $(h/l)\alpha$, while its trace has bounded denominator $hl$. The limit of that trace is irrational, since rationality would put $\alpha$ in an extension of degree at most two. The same elementary norm estimate with the actual minimal polynomial makes the separation effective.

The condition is compatible with full transport support in the unrestricted multiplicative model. With one new odd prime in every cell of a $5\times5$ row/column-product construction, a selected lower pair of rows and upper pair of columns always leave an edge whose exponent differs by one. The model lacks consecutive row and column products; no unconditional exclusion of the remaining consecutive case follows from this construction.
