# An infinite set in the search envelope on periodic classes of arbitrarily high density

For every integer $m\ge 2$ there is an explicit infinite set $S_m\subseteq\mathbb N_0$ such that, for all sufficiently large $N$ divisible by neither $m$ nor $m+1$, its ordered representation count satisfies

$$ |r_{S_m}(N)-2k|\le 2\lceil\sqrt k\rceil, \qquad k=\lfloor\log_2(N+1)\rfloor. $$

The specified rows have natural density $(m-1)/(m+1)$. Their normalized counts converge uniformly on these classes to $2/\log 2$, the same constant as the finite certificate search. Each fixed construction also has a sequence of exceptional rows where the normalized count diverges.

## A mixed count with controlled absolute error

Let $U$ consist of the integers whose base-four digits are 0 or 1, and put $V=2U$. Each nonnegative integer has exactly one representation in $U+V$ by separating its even- and odd-position binary digits. We construct $D\subset V$ and $E\subset U$ consisting of single powers of two. Write $D(x),E(x)$ for their counting functions through $x$.

Start each set with eight distinct powers: $D$ has the odd exponents from 1 to 15 and $E$ the even exponents from 0 to 14. For every $t\ge8$, add to $D$ the power whose odd exponent is closest to $t^2+t/2$, and to $E$ the power whose even exponent is closest to $t(t+1)+(t+1)/2$. In a tie use the smaller exponent. Successive insertion positions on this logarithmic scale differ by more than two, so the specified order is preserved.

For real $z$ tending to infinity, the product $F(z)=D(2^z)E(2^z)$ goes successively through $t^2$, $t(t+1)$, and $(t+1)^2$. Each change takes effect within one unit of the midpoint of the two consecutive product values. While $F(z)=t^2$, the adjacent step sizes are $t$ and $t$. While $F(z)=t(t+1)$, they are $t$ and $t+1$. Thus $|F(z)-z|\le (t+1)/2+1$ in the corresponding intervals. Here $t=\sqrt z+O(1)$, giving

$$ |F(z)-z|\le \tfrac12\sqrt z+O(1). $$

Set $B=U+D$ and $C=V+E$. Both internal sums are unique. For each $h$, the number of ordered pairs in $B\times C$ summing to $h$ is exactly the number of pairs $(d,e)\in D\times E$ with $d+e\le h$: once $d,e$ are chosen, $h-d-e$ has its unique $U+V$ decomposition. With $z=\log_2 h$, this gives

$$ F(z-1)\le r_{B,C}(h)\le F(z),\qquad |r_{B,C}(h)-\log_2 h|\le\tfrac12\sqrt{\log_2 h}+O(1). $$

## Separating the mixed pairs from the two self sums

Take $q=m(m+1)$. In $\mathbb Z/q\mathbb Z$ let $X$ be the multiples of $m$ and $Y$ the multiples of $m+1$. Use representatives between $0$ and $q-1$. The two subgroups have trivial intersection and their sum is the entire group. Define

$$ S_m=\bigcup_{x\in X\setminus\{0\}}(qB+x)\;\cup\;\bigcup_{y\in Y}(qC+y). $$

For a residue $a\notin X\cup Y$, there is exactly one pair $(x,y)\in X\times Y$ with $x+y\equiv a\pmod q$, and $x,y\ne0$. A pair of two $B$-type elements can only have residue in $X$, and a pair of two $C$-type elements can only have residue in $Y$. Thus for $N=qh+a$ and $e=(x+y-a)/q\in\{0,1\}$,

$$ r_{S_m}(N)=2r_{B,C}(h-e). $$

The factor two accounts for both orders. For fixed $q$, $|k-\log_2(h-e)|\le \log_2 q+O(1)$. The mixed estimate gives $|r_{S_m}(N)-2k|\le\sqrt k+O_m(1)$. This lies in the stated band for all sufficiently large $k$, uniformly over the good residues. The fraction of good residues is $(1-1/m)(1-1/(m+1))=(m-1)/(m+1)$.

To exhibit failure on some exceptional rows, fix a nonzero $x\in X$ and $d\in D$. Then $q(U+d)+x\subset S_m$. For each $j$, the $2^j$ elements of $U$ below $4^j$ are closed under reflection around half of $(4^j-1)/3$. They contribute at least $2^j$ ordered pairs at the row $q((4^j-1)/3+2d)+2x$, which tends to infinity and has logarithm $O(j)$. Thus the missing exceptional residues are essential for this construction. The all-row existence assertion remains open.
