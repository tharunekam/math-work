# The original endpoints of small differences and the leading difference constant

Let $A$ be an infinite Sidon set of positive integers whose canonical base-$b$ words form a context-free language, with $b\ge2$. Write $L$ for the language, $A(X)=|A\cap[1,X]|$ and $D_A(X)=|\{v-u:u,v\in A,\ 0<v-u\le X\}|$. The endpoints in this definition may exceed $X$. There exist constants $H,K$ depending only on this language and base such that
$$
  v\le H(1+v-u)^K \qquad(u,v\in A,\ u<v).
$$
This bounds the original marks witnessing the difference. Combined with the counting expansion $A(X)=C(\log_b X)^r+O((1+\log X)^{r-1})$ from the [classification of digit-language growth](DIGIT-LANGUAGE-GROWTH.md), it yields
$$
 D_A(X)=\binom{A(X)}2+O((1+\log X)^{2r-1})
       =\tfrac12 C^2(\log_b X)^{2r}+O((1+\log X)^{2r-1}).
$$

## A finite-fiber relation in Presburger arithmetic

The cumulative cubic bound for $A$ gives polynomial growth of its digit language. A context-free language of subexponential growth is bounded. Thus there are fixed nonempty digit words $w_1,\ldots,w_s$ such that $L\subseteq w_1^*\cdots w_s^*$. [Bridson and Gilman, *Context-free languages of sub-exponential growth*](https://people.maths.ox.ac.uk/bridson/papers/CFpoly/)

Write $W(e)=w_1^{e_1}\cdots w_s^{e_s}$ for $e\in\mathbb N^s$. The set $E=\{e:W(e)\in L\}$ is semilinear. Indeed, take the inverse homomorphic image of $L$ under the map from a fresh letter $a_j$ to $w_j$, and intersect with the regular language $a_1^*\cdots a_s^*$. The resulting language is context-free and $E$ is its Parikh image. Semilinear sets and Presburger-definable sets in nonnegative integers agree. These statements allow repeated encodings of a word. [Parikh, *On context-free languages*](https://doi.org/10.1145/321356.321364) · [Woods, *Presburger arithmetic, rational generating functions, and quasi-polynomials*](https://arxiv.org/abs/1211.0020)

Write $V(e)$ for the represented integer. Although exponentiation itself is outside Presburger arithmetic, the digit at position $j$ counted from the right is a Presburger function of $e,j$. Each block has length $|w_i|e_i$. Linear inequalities identify the block containing $j$, and a congruence modulo the fixed $|w_i|$ gives the digit within its repeated word. Beyond the highest position the digit is zero.

It follows that the relation
$$
  (n,e,f)\in S \quad\Longleftrightarrow\quad
  e,f\in E,\qquad 0<V(e)-V(f)\le b^n
$$
is Presburger. For precision, compare two digit strings by requiring a greatest differing position with the appropriate digit ordering, or equality at every position. To read the digits of $V(f)+b^n$, let $j$ be the least position at least $n$ where the digit of $V(f)$ is below $b-1$. Such a position exists by zero extension. Change the digits at positions $n,\ldots,j-1$ to zero and add one to the digit at $j$. Everything else stays fixed. Both the designation of $j$ and the resulting digit comparisons are Presburger formulas using quantification over positions. Apply them to $V(f)<V(e)\le V(f)+b^n$.

Each fiber $S_n$ is finite. There are at most $b^n$ possible positive differences, and the Sidon condition gives each difference at most one ordered witness $V(f)<V(e)$. Each of these integers has a unique canonical word, and each word has finitely many exponent encodings since its blocks are nonempty. In a finite union of linear sets describing $S$, every nonzero period must therefore have strictly positive $n$ coordinate. A nonzero period with $n$ coordinate zero would give infinitely many different exponent pairs at that piece’s base value of $n$.

Let $B\ge1$ bound all coordinates of all base points and periods in one fixed decomposition of $S$. At parameter $n$ the sum of the multiplicities of the nonzero periods in any representation is at most $n$. Every coordinate of $e$ or $f$ is therefore at most $B(n+1)$. Both represented words have length at most $J(n+1)$, where $J=B\sum_i|w_i|$. This proves polynomial boundedness of the original endpoints by taking $n=\lceil\log_b(v-u)\rceil$. In particular, the argument works for any bounded-semilinear canonical language for which every fixed positive difference has finite multiplicity, even if those multiplicities vary with the difference.

## Counting pairs beyond the cutoff

Pairs of distinct marks at most $X$ already account for $\binom{A(X)}2$ distinct positive differences. Put $n=1+\lfloor\log_b X\rfloor$. The counting expansion for $A$ gives $O((1+\ell)^{r-1})$ marks of each digit length $\ell$ by subtracting the expansions at $b^\ell-1$ and $b^{\ell-1}-1$. It also gives $A(2X)-A(X)=O(n^{r-1})$.

For an additional pair with $X<v\le2X$, there are $O(n^{r-1})$ choices for $v$ and $O(n^r)$ choices for $u$. For $v>2X$ and $v-u\le X$, one has $v/2<u<v$. Their digit lengths differ by at most one. Both lengths are $O(n)$ by the endpoint bound. For each top length $\ell$ there are consequently $O((1+\ell)^{2r-2})$ pairs. Summing to $O(n)$ accounts for at most $O(n^{2r-1})$ further pairs. This proves both asserted asymptotic formulas. For the [six-one ternary words](DIGIT-LANGUAGE-GROWTH.md) the leading constant in powers of $\log_3 X$ is $1/(2\cdot10368^2)$ for differences.

The same calculation retains moving endpoints. Fix $0\le\gamma<1$ and require both marks to exceed $X^\gamma$. The number of their distinct positive differences at most $X$ is
$$
 \tfrac12 C^2(1-\gamma^r)^2 (\log_b X)^{2r}+O((1+\log X)^{2r-1}).
$$
The pairs with both marks at most $X$ contribute exactly $\binom{A(X)-A(X^\gamma)}2$; all pairs reaching farther contribute at most the same error bound as before. The formula also holds with the additional restriction $v\le X^\beta$ for any $\beta\ge1$, since all the pairs contributing its main term have $v\le X$. For both endpoints above $X$, only the error term remains.

For the explicit cubic ternary family the optimal separation exponent can be computed without semilinearity. The last three rows $v_3,v_4,v_5$ of its exponent matrix are independent. Their successive differences recover $c$ and $a$, and then $b$ follows from $v_3$. Therefore at least one of the last three digit positions of the larger mark is missing from the other mark. Distinct row residues prevent it from occurring in a different row. If $H$ is the highest differing position, the absolute difference is at least $3^H-\sum_{j<H}3^j\ge3^H/2$. For the larger mark $V=M(a,b,c)$ one has $H\ge6(a+2b+c)+3$ and $V<3^{12(a+b+c)+6}$, so every difference with larger endpoint $V$ is greater than $\sqrt V/2$. To see optimality, compare $M(0,0,T)$ and $M(0,1,T-1)$ for $T\ge1$. Their two highest tagged positions agree, their highest differing position is $6(T+1)+3$, and their largest position is $12T+5$. The gaps have order $3^{6T}$ while the marks have order $3^{12T}$.

There is also an exact structural conclusion at the geometric cutoffs. Restrict $E$ to the lexicographically first exponent encoding of each represented integer. The Presburger condition excludes a lexicographically earlier vector in $E$ whose digits agree at every position. Each integer in $A$ has a finite nonempty set of encodings, so the restriction preserves every mark exactly once. The number of pairs in the resulting fiber $S_n$ is precisely $D_A(b^n)$, since each positive represented difference has unique ordered endpoints. The finite-fiber Presburger counting theorem implies this is eventually a quasipolynomial of $n$. The asymptotic proved above gives degree $2r$ and the same leading coefficient $C^2/2$ in every residue class. [Woods, Theorem 1.10](https://arxiv.org/abs/1211.0020)

## A short-completion bound without the Sidon condition

Fix any context-free language $L$ over a finite alphabet. For its nonempty words choose a grammar in Chomsky normal form, discarding nonproductive symbols. Assume the nonempty-word language is nonempty, as the other case is immediate. Let $q$ be the number of nonterminals and $M$ the maximum over nonterminals of their shortest terminal yield lengths. All derivations considered below have positive-length yields, and every nonterminal emits a terminal or has exactly two nonterminal children.

For every nonempty suffix $u$ of some word in $L$, there is a word $z u\in L$ of length at most $(Mq+1)|u|$. Choose a shortest possible completing prefix $z$, and put $n=|u|$. An empty prefix suffices if $u\in L$. Otherwise select a parse tree for $z u$ and mark its final $n$ terminal positions. The nodes whose yields contain both marked and unmarked positions lie on a single path from the root. At its last node the two children yield, respectively, a nonempty unmarked prefix and a nonempty marked suffix. Above this node, following the mixed child leaves one pure sibling. If the sibling is on the right it is marked, and if it is on the left it is unmarked.

Let $s$ be the number of ordinary path edges with a marked right sibling. These $s$ siblings and the marked child of the last mixed node yield disjoint nonempty substrings of $u$. Hence $s\le n-1$. Between edges with a marked sibling are at most $s+1$ runs of edges with unmarked left siblings. Each run has at most $q-1$ edges. Indeed, a run of $q$ such edges would visit $q+1$ mixed nodes. Two would have the same nonterminal. Substituting the lower subtree for the upper would delete one or more nonempty left subtrees inside $z$, preserve $u$ at the end, and give a shorter completing prefix.

Every unmarked pure sibling has length at most $M$, including the left child of the last mixed node. A longer yield could be replaced by a shortest yield of its nonterminal without affecting $u$. The prefix is partitioned by at most $(q-1)(s+1)+1\le qn$ such siblings. This proves $|z|\le Mqn$ and the asserted length bound. It does not require an unambiguous grammar. It applies directly to the suffix language, equivalently the left quotient of $L$ by all words, retaining a short witness in the original language.

Apply the lemma to the canonical positive digit language of $A$ and put $C=Mq+1$. For every $n\ge1$ the residues of $A$ modulo $b^n$ all have witnesses in $A\cap[1,b^{Cn}-1]$. For a word of length at most $n$, keep the original word. For a longer word, take its length-$n$ suffix, which may begin with zeros. A short completion has the same final digits and represents a member of $A$ in the required interval. The short-completion argument applies to a language of full canonical words, so these witnesses respect any leading-digit restrictions.

Distinct positive integers in $[1,b^n]$ have distinct residues modulo $b^n$. Therefore, for any positive set with context-free canonical language, even without the Sidon condition,
$$
D_A(b^n)\le |A\bmod b^n|^2\le A(b^{Cn}-1)^2.
$$
The two short residue witnesses need only preserve the difference modulo $b^n$. No bound on the size of the original difference witnesses is needed. If zero is also an element of $A$, allow one additional residue and replace the last upper bound by $(1+A(b^{Cn}-1))^2$.
