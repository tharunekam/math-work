# A zero-free half-plane for saturated rectangles of linear aspect ratio

Suppose $n=k\ge1$ and $m\ge18k$. The minimum matching-cost transform $F_{k,m,k}(z)$ is nonzero throughout $\Re z<m$. Transposition gives the same result with the two vertex classes exchanged. In particular the full conjectured disk holds on this family. The proof uses Wästlund's finite ghost recurrence via the previously established death-queue identification. Square and nonsaturated dimensions are outside this result.

Write $w=(1-z/m)^{-1}$, so $\Re w>0$. For any integer $0\le i<m$ consider the normalized transform $Z_i(w)=\sum_{d=0}^i Q_d(i)$ of the saturated problem stopped at $i$ stages. The reference transform is $((m-1)_{\underline i}/m^i)w^i$. Because each stage has $a_j=1$, the normalized recurrence depends on $i,m,w$ but has no dependence on the final number of stages. Initially it represents the matching transform on $|z|<m$. Both expressions extend analytically to $\Re z<m$: the queue recurrence is rational with nonzero denominators there, and the matching-cost exponential moment is finite for real arguments below $m$, by the established integrability bound or the real queue formula. The final nonvanishing argument also applies directly to the finite queue throughout this half-plane.

## Directed edge words

A word is a finite ordered list of pairs $(x,y)$ of labels in $[i]$, including loops and repeated pairs. Read $y$ as a head. After the $j$th letter let $l_j$ be the number of distinct labels seen in either position, and $d_j$ the number of distinct heads. For a nonempty word use weight
$$
 W=\prod_{j=1}^t\frac{w}{m(l_j-d_j+d_jw)}.
$$
The empty word has weight 1. We claim $Z_i(w)$ is the sum of these weights over all words on $[i]$.

To prove it, fix a word length and a final head count $d$. Group words by equality pattern of all labels, numbering distinct labels by first occurrence. Each pattern with $l$ distinct labels has exactly $(i)_{\underline l}$ injections into $[i]$. Thus its weighted count is a scalar multiple of the falling-factorial basis element $p_l(i)$. On appending a pair to a pattern with $d-1$ heads, there are $i(i-d+1)$ choices in which the new head was previously unmarked. From a pattern with $d$ heads there are $id$ choices with previously marked head. All choices for $x$ are retained. The resulting polynomial counts the new equality patterns *before* the final factor. Applying the diagonal operator $R_d p_l=[w/(l-d+dw)]p_l$ and dividing by $m$ inserts exactly that factor. These are precisely the two operators $K_d$ and $B_d$ in the [falling-factorial recurrence](saturated-poisson.md). Appending a previously marked head corresponds to one $B_d$ step. Consequently the product of Neumann series enumerates every finite word exactly once. Equivalently this follows by induction on the length before summing. At any fixed grid length $i<m$ the weighted coefficient norms converge because $\|B_d\|\le i/m<1$ and there are at most $i$ distinct heads. Absolute convergence also follows by comparison with the next positive weights.

Define $W^+$ by replacing each factor with $1/(m d_j)$. Since $l_j\ge d_j\ge1$ and $\Re w>0$, $|W|\le W^+$. The same word identity in the limiting positive recurrence has $R_d^+=I/d$. Hence its total weight at $i$ and fixed $d$ obeys
$$
 (1-i/m)Q_d^+(i)=\frac{i(i-d+1)}{md}Q_{d-1}^+(i),\qquad Q_0^+(i)=1.
$$
It follows that the total positive weight is exactly $Z_i^+=(1-i/m)^{-i}$, with $Z_0^+=1$. This proof of convergence and of the positive bound does not require an interchange of an unverified complex limit.

## Shuffling disconnected components

For a fixed nonempty set $S$ of labels, sum the weights of words whose set of used labels is exactly $S$ and whose underlying undirected edge graph on $S$ is connected. Denote this sum by $a_{|S|}(w)$ and its positive version by $a_{|S|}^+$. A singleton must contain at least one loop to contribute. These quantities are independent of the ambient label set and $|a_s(w)|\le a_s^+$.

For two fixed words $A,B$ on disjoint used labels, sum over all their interleavings preserving the internal orders. The result equals $W(A)W(B)$. Write $E_A=l_A-d_A+d_Aw$ for the final energy of $A$, with zero for the empty word. The energy of any combined prefix equals the sum of the two corresponding prefix energies. When both words are nonempty, partition interleavings by the origin of the final letter. Induction on combined length gives total
$$
 \frac{w}{m(E_A+E_B)}\{W(A^-)W(B)+W(A)W(B^-)\}=W(A)W(B)
$$
since $W(A^-)=mE_AW(A)/w$ and likewise for $B$. Empty-word boundary cases are direct. The same argument with energies $d_A,d_B$ and numerator $1/m$ applies to $W^+$. Iteration proves exact factorization for any number of components.

Each word splits uniquely into the nonempty connected components of its used labels, with unused labels free. Absolute convergence therefore gives a partition function on disjoint nonempty subsets with activities $a_s$. Separating the component of a fixed label from the case where that label is unused yields for every $1\le j<m$
$$
 Z_j=Z_{j-1}+\sum_{s=1}^j\binom{j-1}{s-1}a_s Z_{j-s}.
$$
The positive model satisfies exactly the same recurrence with superscripts $+$.

## Quantitative domination after deleting one label

Take $K=3k$ and $m\ge6K$. For $1\le j\le K$ the exact positive values give
$$
 \frac{Z_j^+}{Z_{j-1}^+}
 =\frac m{m-j}\left(1+\frac1{m-j}\right)^{j-1}
 \le\frac65 e^{1/5}<\frac32 .
$$
The last strict inequality follows from $e^{1/5}<\sum_{h\ge0}(1/5)^h=5/4$. Thus $Z_{K-s}^+/Z_{K-1}^+\ge(2/3)^{s-1}$. Also $\binom{K-1}{s-1}\ge3^{s-1}\binom{k-1}{s-1}$ for $1\le s\le k$, by comparing the successive factors $(K-h)/(k-h)\ge3$ for $1\le h<s$. Apply the positive recurrence at $K$ and discard its nonnegative terms with $s>k$ to obtain
$$
 \sum_{s=1}^k\binom{k-1}{s-1}a_s^+\,2^{s-1}
 \le Z_K^+/Z_{K-1}^+-1<1/2 .
$$

Induct on $j=1,\ldots,k$ in the complex model. If all preceding ratios $|Z_h/Z_{h-1}|\ge1/2$, then $|Z_{j-s}/Z_{j-1}|\le2^{s-1}$. The recurrence now gives $|Z_j/Z_{j-1}-1|<1/2$, proving the induction step from $Z_0=1$. In particular $Z_k(w)\ne0$. The reference factor is nonzero throughout $\Re z<m$, proving the stated result.

The comparison uses three times as many labels as the target while retaining a positive model below its pole at $i=m$. That step does not cover the square. For nonsaturated rectangles $w_i$ varies with stage; the disjoint-label energy used in the shuffle identity has not been derived there. No full all-dimensions Lean proof is asserted.
