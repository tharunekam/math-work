# A short conic proof for exponent seven in every even degree

Let $K=\mathbb F_{2^m}$ and $L=\mathbb F_{2^{2m}}$, with $m\ge3$. The power map with exponent seven on $L$ has differential uniformity exactly six. The following elementary construction yields a lower bound for the number of derivative values attaining six.

Normalize the nonzero difference to one by scaling. Write $y=x^2+x$. Then $(x+1)^7+x^7=1+y+y^3$. Every $y\in K$ has absolute trace zero in $L$ because the relative degree is two. Each has exactly two preimages under $x\mapsto x^2+x$. The normalized derivative has degree six, so each fibre has size at most six.

For each $t\in K\setminus\{0,1\}$ with $t^2+t+1\ne0$, choose the unique $v\in K$ with $v^2=(t^2+t+1)^{-1}$. Put $u=tv$ and $w=u+v$. The elements $u,v,w$ are distinct and nonzero, and $u^2+uv+v^2=1$. Their three values under $Y^3+Y$ coincide, since
$$u^3+u+v^3+v=(u+v)(u^2+uv+v^2+1)$$
and the same quadratic relation holds for each of the three pairs. This common value of $1+Y^3+Y$ has six normalized derivative preimages in $L$.

Each output determines at most three centres, by the degree of $1+Y+Y^3$. Three distinct centres have six ordered pairs, hence supply at most six ratios $t$. Therefore at least $(2^m-2-2\mathbf1_{2\mid m})/6$ outputs attain six. This is positive for $m\ge3$.

**Subfield consequence.** If $e\mid n$ is even with $e\ge6$, and $k\equiv\pm1\bmod e$, then $x^{1+2^k+2^{2k}}$ on $\mathbb F_{2^n}$ has differential uniformity at least six. On the degree-$e$ subfield its exponent is seven up to multiplication by a power of two modulo $2^e-1$. Frobenius preserves fibre sizes and the six witnesses survive the extension.

Blondeau, Canteaut and Charpin gave the complete differential spectrum of $x^7$ in *Differential Properties of $x\mapsto x^{2^t-1}$*, IEEE Transactions on Information Theory 57 (2011). [Paper](https://www.rocq.inria.fr/secret/Anne.Canteaut/Publications/Blondeau_Canteaut_Charpin11.pdf)
