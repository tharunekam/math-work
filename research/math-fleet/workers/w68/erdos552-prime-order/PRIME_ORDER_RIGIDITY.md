# Square-root rigidity at prime order

Let $p$ be an odd prime and $A$ the adjacency matrix of a simple $k$-regular graph on $p$ vertices, with $0<k<p$. If $P$ is a cyclic permutation of all $p$ vertices and $A^2P=PA^2$, then $AP=PA$.

Write $\bar A$ for reduction modulo $p$. Reindex vertices so that $P$ cyclically permutes the standard basis. A matrix commuting with $P$ has constant entries on each of its cyclic diagonals, so $A^2=\sum_{i=0}^{p-1} b_i P^i$. Its row sum is $k^2$. In characteristic $p$, the summands commute. Frobenius and $P^p=I$ give
$$
 (\bar A^2)^p=\sum_i \bar b_i^{\,p} P^{ip}
              =\left(\sum_i\bar b_i\right)I=\bar k^2 I.
$$

Over an algebraic closure the eigenvalues of $\bar A$ are therefore in $\{\bar k,-\bar k\}$. These are distinct since $p$ is odd and $0<k<p$. If $d$ counts the positive sign with algebraic multiplicity, zero diagonal gives
$$
 0=\operatorname{tr}(\bar A)=\bar k(2d-p)
$$
in characteristic $p$. Hence $p\mid d$. The all-ones vector has nonzero coordinates in $\mathbb F_p$ and satisfies $\bar A\mathbf1=\bar k\mathbf1$, so $d>0$. The inequalities $0<d\le p$ force $d=p$, and Cayley–Hamilton implies $\bar A-\bar k I$ is nilpotent.

Set $B=PAP^{-1}$. Then $B^2=A^2$ and $\bar B-\bar kI$ is also nilpotent. On the space of $p$-by-$p$ matrices over $\mathbb F_p$, the map $X\mapsto\bar A X+X\bar B$ equals the nonzero scalar $2\bar k$ times the identity plus two commuting nilpotents. One nilpotent multiplies on the left by $\bar A-\bar kI$, the other on the right by $\bar B-\bar kI$. Their sum is nilpotent by the binomial formula. This map is invertible. Its integral matrix consequently has a determinant nonzero modulo $p$ and is injective over $\mathbb Q$. The equality $A^2=B^2$ gives
$$
 A(A-B)+(A-B)B=0.
$$
It follows that $A=B$. For graph adjacency matrices the same conclusion follows entry by entry from $\bar A=\bar B$, since entries lie in $\{0,1\}$.

The square-root lemma in PrimeOrderRigidity.lean proves the operator step in an arbitrary ring. If $A-c$ and $B-c$ are nilpotent and the central scalar $2c$ is a unit, then $B+c=(B-c)+2c$ is a unit. For $X=A-B$, equal squares imply $(A-c)X=X(-(B+c))$. A large power kills the left side, while the right multiplier is a unit. Therefore $X=0$.

## Codegree-zero leaves

If the original graph is $C_4$-free, write $L$ for its codegree-zero adjacency matrix. Counting common neighbors yields $A^2=(k-1)I+J-L$. Every automorphism of $L$ then commutes with $A^2$. At prime order, a transitive permutation group has order divisible by $p$ by the orbit–stabilizer theorem, hence contains an element of order $p$ by Cauchy's theorem. Its permutation on $p$ vertices is a single cycle. Square-root rigidity forces this same cycle to preserve $A$. Label its orbit by $\mathbb Z/p$. The graph is then a symmetric circulant. When $k\ge3$ choose distinct nonzero steps $a,b$ with $b\ne-a$. The four distinct vertices $0,a,a+b,b$ form a 4-cycle. Thus every actual leave at odd prime order and degree $k\ge3$ has a nontransitive automorphism group.

This condition applies to all prime orders and to all possible leave connection sets. It still permits graphs with nontransitive leaves. In particular it imposes a structural condition at prime degree-four orders that have explicit positive constructions. The unbounded missing-order assertion in Erdős 552(ii) requires an exclusion covering those remaining leaves.

[W103 adjacency-square identity](https://github.com/tharunekam/math-work/blob/c2916d664b34002e22fd87e2d4ecc9f7f6acee67/research/lefttosolve/Erdos552.erdos_552.parts.ii/w103/ADJACENCY_RANK.md)
