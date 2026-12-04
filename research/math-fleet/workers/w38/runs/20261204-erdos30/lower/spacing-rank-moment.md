# An exact spacing formula for deficient cyclic windows

Let a nonempty subset of a cycle of integer length $v$ have $n$ marks. Order their lifts as $d_0<\dots<d_{n-1}<d_0+v$ and extend them by $d_{i+n}=d_i+v$. For $0\le L\le v$ put $Z_t(L)=|D\cap\{t+1,\ldots,t+L\}|$, with cyclic indices. For $1\le k\le n$ define $G_i(k)=d_{i+k}-d_i$. In particular $G_i(n)=v$.

## The truncated count

For every such $L,k$ one has the integer identity

$$\sum_{t\bmod v}(k-Z_t(L))_+=\sum_{i=0}^{n-1}(G_i(k)-L)_+. \tag{1}$$

At $L=0$ both sides equal $kv$, since $\sum_i G_i(k)=kv$. When the length increases from $L$ to $L+1$, a left summand decreases by one exactly when the new point is a mark and there were fewer than $k$ marks in the previous window. Writing the new point as $d_j$, the old window consists of the $L$ positions immediately before $d_j$. It contains fewer than $k$ marks exactly when $d_j-d_{j-k}>L$. Each arriving mark fixes its start uniquely. Thus the two sides decrease by the same number of units. This also proves the assertion for $k=n$ and the last length $L=v$.

## The eighth moment of a single perfect difference set

Write $\mu=nL/v$, and let $f(z)=(\mu-z)_+^8$. Define $w_k=f(k-1)-2f(k)+f(k+1)$ for $1\le k\le n$. Convexity gives $w_k\ge0$. Since $f(n)=f(n+1)=0$, finite summation of consecutive first differences gives $f(z)=\sum_{k=1}^n w_k(k-z)_+$ for $0\le z\le n$. Applying (1) yields

$$\sum_t f(Z_t(L))=\sum_{k=1}^n w_k\sum_i (G_i(k)-L)_+. \tag{2}$$

Suppose each nonzero residue is an ordered difference of two marks in precisely one way. The $n(n-1)=v-1$ values $G_i(k)$ for $1\le k<n$ then run through the integers $1,\ldots,v-1$ exactly once. Write $K(d)$ for the rank $k$ at which distance $d$ occurs. Equation (2) becomes

$$vM_8^- =\sum_{d=L+1}^{v-1}(d-L)w_{K(d)}+n(v-L)w_n. \tag{3}$$

The last term vanishes if $\mu\le n-1$, as happens for the growing windows $L\asymp qr$, $r=o(q)$ and $n=q+1$. The extra term retains the exact formula for lengths near $v$. Translation of the marks preserves the formula. Every choice of cyclic generator specifies an ordering and has its own $K$.

## Projective interpretation of the rank

Let $\alpha$ represent a generator of $\mathbb F_{q^3}^*/\mathbb F_q^*$, whose order is $v=q^2+q+1$. Label the projective points by $P_j=[\alpha^j]$ and call $P_0=[1]$. For $1\le d<v$ let $C_d$ be the unique projective line through $P_0$ and $P_d$. Fix any projective line and take its exponents as the Singer set $D$. Its translates give all projective lines. Indeed, a stabilizer acts freely on the $q+1$ points of the line, so its order divides both $q+1$ and $v$, which are coprime. Then

$$K(d)=\#\{1\le j\le d:C_j=C_d\}. \tag{4}$$

For the unique ordered pair of marks separated by $d$, translate the first mark to exponent zero. The resulting line is $C_d$. Its points in positions $1,\ldots,d$ are precisely the marks passed on the way to the second endpoint, including it. This proves (4). Each of the $q+1$ lines through $P_0$ labels $q$ positions in the word $C_1,\ldots,C_{v-1}$. Its successive occurrence ranks are $1,\ldots,q$.

For a concrete field formula set $u=\alpha^d$, $T_d=u^q-u^{q^2}$. The element $u$ lies outside $\mathbb F_q$, so $T_d\ne0$. Both $\operatorname{Tr}(T_d)$ and $\operatorname{Tr}(uT_d)$ vanish by cyclic permutation of the conjugates. Nondegeneracy of the trace pairing shows that the functional $x\mapsto\operatorname{Tr}(T_dx)$ has kernel equal to the two-dimensional span of $1,u$. Consequently (4) can alternatively be computed by counting the $1\le j\le d$ for which $\operatorname{Tr}(T_d\alpha^j)=0$. This holds in every characteristic and for each unit power of the original generator.

## A condition with a direct interpretation as sparse arcs

For a nonnegative integer $b<n$ and $1\le H\le v$, there exists an arc of $H$ consecutive positions containing at most $b$ marks if and only if $\max_i G_i(b+1)>H$. To see the forward implication, move the start of the arc counterclockwise to the nearest preceding mark, preserving the convention that the initial position is excluded. No marks enter from its left. Conversely an arc of length $H$ starting just after a mark with $G_i(b+1)>H$ contains at most $b$ marks. If $b+1<n$, the equivalent projective condition is that some line through $P_0$ contains at most $b$ points among $P_1,\ldots,P_H$, for $H<v$. This follows by interpreting the first $b+1$ occurrence ranks with (4). Thus the growing half-density question can be phrased using the $q+1$ lines of one pencil for each generator. It still requires uniform control over all unit generators.

Equation (3) weights every excess waiting length by the curvature of the negative eighth power at its occurrence rank. A bound $O(vr^4)$ for the weighted sum, uniform over generators at the required lengths, is exactly the outstanding eighth-moment target. The finite identity supplies no such uniform bound by itself.
