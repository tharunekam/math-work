# Independent review of the all-board logarithmic gain

The manuscript `uniform-log-rectangle.md`, SHA-256 `d5a042469d38c91a8b0a1f803728c5539dc9273a2c7aa0d0fad7a248ccfb7209`, proves the stated ordinary full-disk sufficient condition $\max(m,n)\ge C k^2/\log k$ for all sufficiently large ranks. I checked the following points against the exact death-count recurrence and centered binomial transform.

1. Writing $r_j+G_j(r_j-r_{j-1})=h_j$ gives the displayed increment equation by subtraction. For the sorted board, the ratio $b_j/a_{j-1}\le1$ is precisely $n-k+j\le m$. The maximum-modulus calculation at $u=-1$ and monotonicity of $G_j(-1)$ therefore bound the propagation of increments by one.
2. For $\beta\ge1/2$, splitting at $k/2$ bounds the sum of $|1+G_j|^{-1}$ by an ordinary harmonic sum from either end. For $\beta\le1/2$, $\Re H_j\ge1-K_k>0.48$. The derivative of the bracket in $V_j$ is $1-b(b+1)/(j+b)^2\in[0,1]$ for $j\ge1$, and its derivative is nondecreasing. This proves the total-variation estimate including $b=0$. The forcing divided by $H_j$ then has total variation $O(1/k)$.
3. Unsimplified degree defect is $(1-d/j)a^d-(d/j)P_j a^{d-1}-(1+d\gamma_j)g^d$. Substituting the true first-moment equation gives precisely the displayed first-order Taylor cancellation and lower-degree defect. At $d=j$ the old degree-$d$ coefficient is zero. Translation of the old errors costs $(1+2/(kM))^d$, and the residual margin absorbs the lower degree at $M=1000$. Summing $|s_j|^2+|s_j|/j$ gives $O(\log^2(2k)/k)$ uniformly. Inverting the final translation gives a pure exponential-in-degree multiplier, as used in the exponential generating-function comparison.
4. The absolute error holds for each complex marking variable, including its falling-factorial tail at $d>k$. With $w=1$ its ratio to the comparator tends uniformly to zero after choosing $c>0$ with $c(B+7)<1$.

This review covers the ordinary proof. It makes no assertion about a Lean checker for the asymptotic argument.
