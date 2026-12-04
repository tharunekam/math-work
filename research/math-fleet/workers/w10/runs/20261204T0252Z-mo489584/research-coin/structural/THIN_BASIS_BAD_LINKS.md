# A thin rank-three basis has few failed extensions of each optimal pair

Assume the period-one eventual-rank-three branch and the thin counting bound \(N(X)=|S\cap[1,X]|=O(X^{1/3})\). The latter is the separate weighted repair-counting result; the argument here is conditional on it. Let \(f\) be shortest length and \(A_2=\{n:f(n)\le2\}\). For an optimal two-coin multiset of total \(u\), write \(B(u)=\{s\in S:f(u+s)\le2\}\). The signed augmentation lemma gives \(u+\sum J\in A_2\) for every finite subset \(J\subseteq B(u)\). All failing two-coin multisets are edges or loops of a partial matching. In particular among \(M\) denominations there are at least \(\binom{M}{2}-M\) distinct sums of two different denominations: all pairs whose sum is not a denomination have a unique shortest representation.

## Uniform power saving for a link

For each fixed \(C\ge1\), uniformly over \(u\le CX\) with \(f(u)=2\),
\[
                  |B(u)\cap[1,X]|=O_C(X^{2/7}).
\]
Let \(K\) be the left side. A bounded \(K\) is immediate. For large \(K\), set \(k=\lfloor K/4\rfloor\), reserve the \(k\) smallest and the \(k\) largest of these bad denominations, and denote the remaining set by \(D\). Then \(|D|\ge K/2\). For every even \(j\) from zero to \(k-2\), take a sum \(h_j\) of the \(j\) largest reserved coins and the \(k-2-j\) smallest reserved coins. As \(j\) increases by two, two low reserved coins are removed and two high reserved coins are added. All high ones exceed \(\max D\), and all low ones are below \(\min D\), hence \(h_{j+2}-h_j>2(\max D-\min D)\). Consequently the intervals of possible totals \(u+h_j+x+y\), for different \(j\) and \(x,y\in D\), are disjoint. For each \(j\) they contain \(\gg K^2\) distinct totals with \(x\ne y\). All are rank at most two by augmentation, because every displayed sum added to \(u\) uses distinct bad denominations. This yields \(\gg K^3\) members of \(A_2\) up to \((C+k)X\).

For every \(Y\), \(|A_2\cap[0,Y]|\le 1+N(Y)+\binom{N(Y)+1}{2}=O((1+Y)^{2/3})\). Thus \(K^3\ll_C (KX)^{2/3}\), proving the exponent \(2/7\).

## The mean number of three-coin representations

At most \(O(N(X)^2)\) triples of coins of total at most \(X\) either have a repeated member or contain a nonoptimal pair. The latter bound follows by choosing one endpoint of a matched pair and then the remaining coin. Every other nonoptimal triple gives an optimal pair of total \(u\le X\) and a bad extra coin. There are \(O(N(X)^2)\) possible such pairs, each with \(O(X^{2/7})\) possible extra coins. Hence there are \(O(X^{20/21})\) nonoptimal ordered triples up to total \(X\). Exactly one optimal unordered triple represents each total of rank three. The \(O(X^{2/3})\) totals in \(A_2\), the finite initial totals of higher rank, and all repeated-coordinate triples can be absorbed in the same error. For ordered triples this gives
\[
  \#\{(a,b,c)\in S^3:a+b+c\le X\}=6X+O(X^{20/21}).
\]

For \(F(t)=\sum_{s\in S}e^{-ts}\), Stieltjes summation yields \(F(t)^3=6/t+O(t^{-20/21})\) as \(t\downarrow0\). In particular \(F(t)\sim 6^{1/3}t^{-1/3}\). The Laplace–Stieltjes form of Karamata's Tauberian theorem for the nondecreasing function \(N\) gives \(N(X)\sim 6^{1/3}X^{1/3}/\Gamma(4/3)\). The three-term error is an averaged bound. It does not control the second moment of the number of representations of a particular exceptional total, which can affect counts of three-term differences.
