# Denomination mates and their effect on shortest triples

Write \(R(n)\) for the unique shortest multiset and \(A_q=\{n:|R(n)|\le q\}\). For a denomination \(d\), call \(m\) a mate if \(m,d+m\in S\). The earlier public problem brief identifies uniqueness of the mate. The proof below derives it directly from the canonical hypotheses. The counting and localization deductions are handwritten.

## A denomination has at most one mate

If \(a+b=c+e>0\) is represented by two distinct unordered pairs of coins, then \(a+b\) is a coin. Otherwise the two pairs are simultaneously shortest. Suppose \(d,u,u+d,v,v+d\) are coins with \(0<u<v\) and \(d>0\). Set \(L=u+d\). From any later pair of coins \(x,x+d\) with \(x>u\), compare \(u+(x+d)\) and \((u+d)+x\). Their common total \(x+L\) must be a coin, since \(u\) differs from both \(u+d\) and \(x\). Next compare \(d+(x+L)\) and \((u+d)+(x+d)\). These are distinct since the terms on the second side both exceed \(d\). Thus \(x+L+d\) is a coin too. Induction gives all \(v+tL\) as denominations. For any \(a\) the choice \(t=\lfloor a/L\rfloor+1\) places a denomination in \((a,a+v+L]\), violating the stated gap condition at \(D=v+L\).

In particular a doubled denomination can have only itself as mate. All failing two-coin multisets are the edges and loops of a partial matching on \(S\). A single output coin can have several distinct pair decompositions. In that event the pairs are disjoint in denominations.

## Many coins have no two-coin decomposition

Let \(A(X)=|S\cap[1,X]|\) and let \(P(X)\) count those coins in this interval that admit no two-coin decomposition. Select one defining pair for each of the other coins at most \(X\). Draw edges from each distinct input to its output. Each input has at most one outgoing edge by mate uniqueness. Each edge strictly increases the denomination. The finite graph is a forest with indegree zero at the \(P(X)\) primitives, indegree one at doubling nodes, and indegree two at the other nodes. If \(C\) is the number of components and \(J\) is the number of indegree-two nodes, counting the edges gives \(J=P(X)-C\).

Partition the nodes into maximal chains obtained by following unary doubling edges. Each chain starts at a primitive or a node with two inputs. The chain has length at most \(1+\lfloor\log_2 X\rfloor\). Therefore
\[
 A(X)\le(2P(X)-C)(1+\lfloor\log_2 X\rfloor).
\]
If every sufficiently large amount has a representation of length at most \(H\), counting representations up to \(X\) gives \(A(X)\gg_H X^{1/H}\). Thus \(P(X)\gg_H X^{1/H}/(1+\log X)\). Finite generating families of pair contractions cannot account for a bounded-rank counterexample.

## Uniform control of squarefree triples in the period-one rank-three case

Assume the w05 paper profile with period one and eventual maximum three. Then \(A_2\) has upper Banach density zero. In any interval \((y,y+X]\) containing \(M\) coins, at most \(M\) of its \(M(M+1)/2\) unordered pairs with repetition are nonoptimal, by the partial matching. Every remaining pair has a different total, in \(A_2\cap[2y+2,2y+2X]\). Taking the supremum over \(y\ge0\) proves
\[
 \sup_y |S\cap(y,y+X]|=o(\sqrt X).
\]
A repeated three-coin representation of a total at most \(X\) has the form \(2a+b\) with \(a,b\le X\), giving at most \(A(X)^2=o(X)\) such totals. The unique squarefree normal triples of totals at most \(X\) consequently number \((1-o(1))X\) for every large \(X\). Likewise, after fixing a cutoff \(M_0\), triples containing a coin at most \(M_0\) account for only a finite union of translates of \(A_2\). The scout's uniform link-cover result therefore holds on all scales. In particular for any prescribed count \(L\) and cutoff \(M_0\), some fixed bounded interval of denominations above \(M_0\) supplies at least \(L\) normal completions for **every** optimal pair. Indeed the number of edges with a vertex from a given list of \(t\) coins is at most \(tA(X)^2\). Different pairs can require different completions.

## Localizing every paired direction

More generally suppose \(A_q\) has zero upper Banach density and \(q\ge1\). Fix positive \(c,m\) with \(c,m,L=c+m\) all coins. Then there is a radius \(K=K(q,c,m)\) such that if \(x,x+c\in A_q\), some point of \(A_{q-1}\) lies within \(K\) of \(x\).

If \(x\) and \(x+c\) have rank exactly \(q\), the two candidates at \(x+L\) are \(R(x)+\{L\}\) and \(R(x+c)+\{m\}\). If they coincide, \(L\) lies in \(R(x+c)\) because \(L\ne m\). Deleting it puts \(x+c-L\) in \(A_{q-1}\). If they differ then uniqueness implies \(x+L\in A_q\). Repeat from \(x+c,x+L\), which differ by \(m\), comparing the additions \(L,c\). Either there is a lower-rank witness nearby or \(x+L+c\in A_q\). Whenever either starting rank is already below \(q\), that starting point is itself a witness. This inductively constructs \(x+jL,x+jL+c\in A_q\) for \(0\le j\le N\) if there is no lower-rank witness within \((N+2)L\) of \(x\). In an interval of length \(NL+1\) this yields \(N+1\) distinct points of \(A_q\), impossible for sufficiently large \(N\), uniformly in \(x\). All deletion totals are nonnegative whenever the specified denomination belongs to the actual multiset.

This gives the w05 fixed-direction localization for all paired coins, including pairs of different values. The earlier translation argument also gives it for \(|s-c|\) where \(s\in S\) and \(s\ne c\). For \(q=2\), it follows that for a fixed paired \(c\), only \(O_c(A(X)+1)\) pairs of coins of total at most \(X\) can fail to attain rank three upon adding \(c\). Their sums either are coins or lie in a bounded neighborhood of a coin or zero. This counts exceptions and does not identify every large pure pair as good by itself.

Unboundedly many primitive denominations may have no mate at all. The arguments do not localize every coin, bound all triple multiplicities at exceptional two-coin totals, or settle the bounded-rank case.
