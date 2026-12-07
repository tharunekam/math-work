# Short-interval quadratic-root Vandermonde bound and physical dispersion of rational folds

Research only. Exact root remains open. Continuation of RATIONAL_HEIGHT.md, not a construction by a residue envelope.

## 1. Uniform short-interval root lemma

Let q>=1 and C be integers, t>=3, d=t(t-1)/2, E=sum_{j=0}^{t-1} floor(j/2)=floor((t-1)^2/4), alpha=2E/d, beta=1-alpha (1/t for odd t, 1/(t-1) for even t). Any t distinct integers Y_i satisfying Y_i^2=C mod q^2 have span H>=q^alpha. Indeed, use the monic polynomials f_j(X)=X^(j mod 2)(X^2-C)^floor(j/2) of degree j. The coefficient change from monomials is triangular with diagonal 1, so det(f_j(Y_i)) is the ordinary Vandermonde product. Column j is divisible by q^(2 floor(j/2)). Thus q^(2E) divides the nonzero determinant, whose absolute value is at most H^d. No primality, unit or squarefree hypothesis. In particular an interval of span strictly less than q^alpha contains at most t-1 distinct integer roots. This is a count of actual integers, not just allowed residue classes.

## 2. Far pinned points with arbitrary denominators

Normalize vertical spacing to 1. Both colors lie in integer horizontal columns, with all vertical coordinates rational. Each opposite column consists of an arbitrary subset of one translate of an integer interval of diameter <=R, R>=1. There are at most m such columns; squared horizontal gaps from the pin are integers in [0,W^2], W>=1. Let N be the number of opposite points whose absolute vertical difference v from the pin satisfies v>=L, and let K be the complete cross-distance palette size (equivalently squared distances). Put Q=8R^2, and take L>=W^2 Q^beta.

Each squared distance D=x^2+(k+a/q)^2 with reduced rational vertical coordinate a/q+k has reduced denominator exactly q^2, so q is invariant on a distance fiber. If q<=Q and two selected points are in that fiber then |v-v'|<=W^2/(2L), since (v+v')|v-v'|=|x^2-x'^2|. The nonnegative integers Y=qv in this fiber satisfy Y^2=q^2D mod q^2. Their span is at most q W^2/(2L)<=q^alpha/2. By section 1 there are at most t-1 different absolute heights. Each absolute height determines the squared horizontal gap, allowing at most two columns and two signs of the vertical height. Therefore the actual number of far points in a low-denominator distance fiber is at most 4(t-1), even if many columns share the same rational residue.

For q>Q, q/gcd(q,2)>4R^2. The preceding RATIONAL_HEIGHT.md pair-factor proof gives at most one common actual distance between two opposite columns of unequal squared horizontal gaps and the same reduced denominator. Briefly: writing the equal-distance equation as (q(k-l)+a-b)(q(k+l)+a+b)=q^2(x_l^2-x_j^2), each odd p^e||q divides precisely one possible sign factor, determined by a,b mod p; that factor must be divisible by p^(2e). For 2^e||q, e>=2, exactly one factor is divisible by 4, fixed by a,b mod 4, and must be divisible by 2^(2e-1); e=1 imposes no restriction. Thus k-l and k+l are fixed modulo coprime factors Q_-,Q_+ of q/gcd(q,2), and max(Q_-,Q_+)>2R. The corresponding row sum/difference has interval span <=2R, so at most one possible value, and the other is uniquely determined by the nonzero fixed product. Different denominators have no common values. Each high-denominator column is injective in squared distance (reflection of two distinct rows would require q|2a, impossible). Equal squared horizontal gaps pair at most two columns; their ordered intersection sum is <=N_high. Counting column memberships (which equal point multiplicities here) gives high-denominator energy <=2N_high+m(m-1). All low and high palettes are disjoint by exact reduced denominator, and low energy <=4(t-1)N_low. Thus for actual far point counts per distance F_D,

 sum F_D=N, sum F_D^2 <= 4(t-1)N + m(m-1),

and Cauchy-Schwarz proves the unconditional actual pinned lower bound

 N^2 <= K [4(t-1)N + m(m-1)].

No assumptions on horizontal column spacings beyond integer gaps, denominator, maximum height, residue multiplicity, row interval origins, or completeness of row masks. This is a statement about actual Euclidean palettes. It is not a bound on arbitrary noncolumn configurations.

## 3. Balanced consequence, optimized growing t

Assume both colors have n points, at most m columns each and the preceding interval-span hypothesis in every column, with common W bounding all cross horizontal gaps and m^2/n bounded. If K[4(t-1)n+m(m-1)]<n^2/4 then at every pin fewer than n/2 opposite points have vertical difference >=L. Any two same-color pins have a common opposite point at vertical difference <L from both, so each color has vertical diameter <2L. Every pin has some opposite point within L, so union vertical diameter <3L.

For K=o(n/sqrt(log n)), select t=floor(n/(32K)) for all sufficiently large n (K>=1). Then t>=3 and 4(t-1)Kn<=n^2/8, and Km(m-1)=o(n^2). With R<=n^O(1), beta<=1/(t-1)=O(K/n), hence the complete configuration satisfies

 log(max(1, vertical_diameter/W^2)) <= log(3)+O((K/n) log(8R^2)) = o(sqrt(log n)).

In particular consecutive m columns and r rows with m/r bounded and polynomial row span cannot realize the target by vertical dispersion beyond (m-1)^2 exp(o(sqrt(log n))) in units of common row spacing. This closes a quantitative physical-height escape, not the root: the remaining polynomial-height and heavy residue-class configurations are not excluded. The argument permits unbounded rational denominators and correlated signs. No claim of novelty relative to the wider literature; independent human/Lean review pending.
