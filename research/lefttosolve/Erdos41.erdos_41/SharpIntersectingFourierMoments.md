# Sharp weighted fourth and sixth moments of integer B₃⁺ sets

Let $A\subset\mathbb Z$ have the $B_3^+$ property, so equal triple sums share a vertex, with repetitions allowed. For finitely supported complex coefficients $f_a$ put $F(t)=\sum_{a\in A}f_a e^{2\pi iat}$ and $M=\sum_a|f_a|^2$. Then
\[
                     \int_0^1|F|^4\le3M^2,\qquad
                     \int_0^1|F|^6\le15M^3 .
\]
Both constants are sharp. The structure from [BalancedIntersectingTriplePartition.md](BalancedIntersectingTriplePartition.md) also characterizes individual sets whose optimal constant attains either supremum. This is a finite Fourier estimate and does not establish the growth conjecture.

## Exact unweighted energy

For a finite $A$ of size $n$, let $K_4$ be the number of unordered nontrivial equalities between two unordered pairs using four distinct vertices, and $K_3$ the number using three distinct vertices (one pair diagonal). The complete off-diagonal collisions of unordered triple sums are uniquely the expressions $P+\{z\}=Q+\{z\}$, with $P,Q$ one such pair relation and arbitrary $z\in A$. Indeed intersection is nonempty, and if two occurrences canceled one would also cancel the third. Exactly one common occurrence remains, so there is no overcount even when $z$ already appears in one of the pairs.

Writing $E_j=\int|\sum_{a\in A}e^{2\pi iat}|^{2j}\,dt$, permutation counts give
\[
  E_2=2n^2-n+8K_4+4K_3,\qquad
  E_3=6n^3-9n^2+4n+72(n-2)K_4+(36n-60)K_3.
\]
For a proper pair identity, a common anchor outside its four vertices gives $2\cdot6\cdot6$ ordered triple pairs; each of its four vertices gives $2\cdot3\cdot6$. For a diagonal identity the contributions are $2\cdot3\cdot6$ outside its three vertices, $2\cdot1\cdot6$ at the center, and $2\cdot3\cdot3$ at each of the two other vertices. The diagonal terms with identical unordered triples are counted by their permutation multiplicities.

By the component description, $K_4=\sum_C\binom{m_C}2$ and $K_3=\sum_C\delta_Cm_C$, where each component has $m_C$ two-element arms and optionally $\delta_C\in\{0,1\}$ central singleton arms. A free vertex is treated as one singleton with $m_C=0$. The sharp unweighted maximum of either energy at any given $n$ is obtained by placing all vertices in a single symmetric class with $\lfloor n/2\rfloor$ two-element arms and one central singleton exactly for odd $n$. To check the upper bound, take $aK_4+bK_3$ for $(a,b)=(8,4)$ or $(72(n-2),36n-60)$. For $n\ge3$ both have $a\ge b\ge0$. Combining two abstract components into one of their combined size never decreases the expression. With at most one center the gain follows by expanding $\binom{m_1+m_2}2$. With two centers they become one additional two-element arm, giving gain $am_1m_2+(a-b)(m_1+m_2)$. Small $n$ is immediate. The stated symmetric examples below realize these values.

## Weighted estimates and inverse bounds

Apply the component description to the set itself; alternatively all the following upper estimates can use the finite support of $f$. For each two-element arm $\{p_i,q_i\}$ put $u_i=|f_{p_i}f_{q_i}|$ and $U_C=\sum_i u_i$. Let $v_C=|f_c|^2$ for a central singleton and zero otherwise. Put $S_C=\sum_{a\in C}|f_a|^2$, so $S_C\ge 2U_C+v_C$. A relation from two full double arms has absolute coefficient product $u_i u_j$ whether the arms are equal-gap pairs or antipodal pairs. One with a central singleton has product $v_Cu_i$.

The part of the sixth moment with equal unordered triples is at most $6M^3$, since any ordered triple has at most six permutations. For other pairs, the anchor $z$ contributes weight $|f_z|^2$, a proper relation uses at most 72 ordered choices, and a diagonal relation at most 36. Taking absolute values of the remaining products,
\[
  \int|F|^6 \le 6M^3+
     9M\sum_C\left(4U_C^2-4\sum_{i\in C}u_i^2+4v_C U_C\right).
\]
The same calculation for two summands uses at most $8$ and $4$ orientations, yielding
\[
  \int|F|^4 \le 2M^2+
      \sum_C\left(4U_C^2-4\sum_{i\in C}u_i^2+4v_C U_C\right).
\]
The parenthesis is at most $S_C^2$, and $\sum S_C^2\le M^2$. This proves both universal bounds.

There is a more precise estimate. If every component has at most $L$ arms, counting the optional singleton, then
\[
                   \int|F|^4\le(3-1/L)M^2,\qquad
                   \int|F|^6\le(15-9/L)M^3 .
\]
Indeed the difference between $S_C^2$ and the parenthesis above is
\[
         S_C^2-(2U_C+v_C)^2+v_C^2+4\sum_i u_i^2
                 \ \ge\ S_C^2/L
\]
by Cauchy–Schwarz applied to the at most $L$ entries $2u_i$ and the optional $v_C$. This contains the ordinary $B_3$ fourth and sixth moment constants $2$ and $6$ when all vertices are free.

Conversely, any sequence of components with unbounded arm count provides arbitrarily many complete double arms in a single component. Uniform weights on $m$ such arms give, at $n=2m$, $K_4=\binom m2,K_3=0$. The exact formulas tend to $3$ and $15$ after division by $n^2$ and $n^3$, respectively, so an individual $B_3^+$ set has supremal constant $3$ (or $15$) if and only if its arm counts are unbounded. For concrete integer examples take $\{\pm 10^j:1\le j\le m\}$ with an optional $0$. Any equal triple sums have the same signed coefficient vector because the base 10 digits of their difference have modulus at most 6. If a reduced coefficient is nonzero, both triples contain the corresponding signed power; if all are zero, each triple has a zero by parity. Thus these examples are $B_3^+$. The symmetric examples with a center also realize the exact odd finite maxima. A parallel example is the infinite two-sheet construction in the companion note.

For a near-extremizer with $M>0$ and $\int |F|^6\ge(15-\varepsilon)M^3$, the deficit estimate explicitly forces
\[
 M^2-\sum_C S_C^2
 +\sum_C\left(S_C(S_C-2U_C-v_C)+v_C^2+4\sum_{i\in C}u_i^2\right)
             \le \varepsilon M^2/9.
\]
In particular some component has mass at least $(1-\varepsilon/9)M$; the mass mismatch between the two ends of its arms, measured by $\sum_i(|f_{p_i}|-|f_{q_i}|)^2$, is at most $\varepsilon M^2/(9S_C)$ for that component. No individual central singleton carries more than $\sqrt{\varepsilon}M/3$. These estimates also apply when the integer support and the coefficients change together.
