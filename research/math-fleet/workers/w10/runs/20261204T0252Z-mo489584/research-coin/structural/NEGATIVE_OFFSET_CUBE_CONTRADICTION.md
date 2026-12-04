# Negative-offset cubes exclude the critical bounded-rank profile

This is a handwritten proof. The finite-cube and mate Lean receipts cover their specified lemmas only. The combinatorial count uses the discrete Loomis–Whitney inequality and a protected-label deletion argument. The scalar argument applies to every period, including period one, using the actual original optimal ranks. A complete source theorem still requires establishing the bounded-rank and periodic-profile inputs from the original assumptions and checking the resulting proof.

## Inputs and units

Let \(S\subset\mathbb N_{>0}\) have a unique shortest multiset at every positive integer, let \(f(n)\) be its cardinality, and put \(f(0)=0\). Suppose the previous bounded-rank profile gives a period \(p\ge1\), a typical zero-residue height \(H\ge2\), and only finitely many denominations outside \(p\mathbb N\). Write \(D=\{s/p:s\in S,\ p\mid s\}\), \(M(X)=|D\cap[1,X]|\), and \(g(x)=f(px)\) for nonnegative integer \(x\). All denominations used as variable labels below belong to \(D\); optimal multisets in the definition of \(g\) are those in the original \(S\), and may contain exceptions. Let \(q=H-1\).

Use these previously established paper consequences of that profile:

1. \(M(X)\sim C X^{1/H}\) for some positive constant \(C\). Its exact value is unnecessary.
2. For each \(1\le r\le q\) and signed integral offset \(b<0\) or nonnegative \(b\) with \(g(b)\ge r\), there are \(O_H(\log^{O_H(1)}(2X))\) labels \(s\in D\cap[1,X]\) with \(b+s\ge0\) and \(g(b+s)\le r\), uniformly in \(b\). Write \(L(X)\ge1\) for a common such bound. The elementary iterated equal-block proof gives enough here.
3. For negative \(d\) and a finite set of its labels satisfying \(d+s\ge0\), \(g(d+s)\le q\), every nonempty subset \(J\) satisfies \(d+\sum J\ge0\) and \(g(d+\sum J)\le q\). This is the signed subset-augmentation lemma. At a smallest failing set of size at least two, every optimal deletion plus the omitted label is a representation of length at most \(q+1\). Failure forces all of them to be the same unique optimum of length \(q+1\), containing the distinct original denominations \(ps\) for every \(s\in J\). Its leftover sum \(pd<0\) is impossible.

For self-containment of the remaining bookkeeping, among ordered words of \(j\le H\) labels in \(D\cap[1,X]\), there are \(O_H(M(X)^{j-1} L(X))\) whose original payment is nonoptimal. Classify by the first failed prefix. If its length is \(r+1\), the preceding prefix has true rank \(r\), and its next label is one of at most \(L(X)\) bad partners. All other positions are unrestricted. A pure one-label payment is always optimal. Further, \(\#\{0\le x\le kX:g(x)\le q\}=O_{H,k}((1+M(X))^q)\) for fixed \(k\). Any such total has at most \(q\) coins, each either one of the fixed finite exceptional denominations or a pure coin in \(D\cap[1,kX]\). Regularity makes \(M(kX)=O_k(M(X))\).

## A signed central singularity gives arbitrarily many partners

Let \(A_X=D\cap[1,X]\) and \(\alpha=1/H\). The measures \(X^{-\alpha}\sum_{s\in A_X}\delta_{s/X}\) on \([0,1]\) converge weakly to the measure with density \(C\alpha t^{\alpha-1}\). Their fixed finite products converge as well. The limiting density of the sum of \(q\) independent coordinates from this finite measure, for \(0<y<1\), is \(b y^{q\alpha-1}=b y^{-\alpha}\) for a fixed \(b>0\). This follows by scaling the integral over the simplex (and differentiating its cumulative \(c y^{q\alpha}\)); on \(y<1\) no individual-coordinate truncation is active.

For fixed \(0<\varepsilon<1/8\), count ordered \(a_1,\ldots,a_q,s\in A_X\) such that \(-2\varepsilon X\le a_1+\cdots+a_q-s\le-\varepsilon X\). After division by \(X^{(q+1)\alpha}=X\), the count tends to the limiting strip mass, because its two boundary hyperplanes have zero measure. For \(2\varepsilon\le y\le1/2\), take \(y+\varepsilon\le s/X\le y+2\varepsilon\). There \((s/X)^{\alpha-1}\ge(2y)^{\alpha-1}\). The strip mass is at least
\[
 c_H\varepsilon\int_{2\varepsilon}^{1/2} y^{-\alpha} y^{\alpha-1}\,dy
 =c_H\varepsilon\log(1/(4\varepsilon)),
\]
where \(c_H>0\) is independent of \(\varepsilon\). This proves the divergence needed below without a uniform local-limit theorem or an interchange of the two limits.

Discard the tuples with nonoptimal numerator word \((a_1,\ldots,a_q)\). Their count is \(O_H(M(X)^qL(X))=o(X)\), including the choice of the last label \(s\). For every remaining tuple put \(d=\sum_i a_i-s<0\). Then \(g(d+s)=q\). At fixed \((d,s)\) the numerator is the unique optimal multiset in the original system, giving at most \(q!\) ordered words. Thus for any prescribed finite integer \(K\), choose \(\varepsilon\) small enough first. For all sufficiently large \(X\), the number of distinct pairs \((d,s)\) in this strip with \(g(d+s)=q\) exceeds \(2K(\varepsilon X+2)\). There are at most \(\varepsilon X+2\) possible negative integers \(d\), each giving at most \(L(X)\) partners by input 2. Consequently \(\gg_{K,\varepsilon}X/L(X)\) different offsets each admit at least \(K\) distinct partners with \(g(d+s)=q\). All their singleton amounts are positive.

## Every protected label has a path to the top

Set \(K=k=H+1\) in the preceding count. For each retained offset choose any \(k\) distinct labels of exact singleton rank \(q\). Input 3 puts every nonempty shifted subset at rank at most \(q\), and all such amounts are positive. Fix any of its labels \(i\) as a protected member.

For every remaining subset \(J\) containing \(i\) and at least one other member, some \(s\in J\setminus\{i\}\) satisfies
\[
 g(d+\sum J)\le g\bigl(d+\sum(J\setminus\{s\})\bigr).
\]
If every such deletion led to a strictly smaller rank, then appending the omitted original denomination \(ps\) to its deletion's optimum would give a representation of the full face of length at most the deletion rank plus one. Strict increase says this is exactly the full rank, so uniqueness forces the same full optimum to contain every \(ps\) with \(s\in J\setminus\{i\}\). Removing these distinct coins leaves a representation of \(p(d+i)\) using at most \(q-(|J|-1)<q\) coins. Its actual rank is \(q\), a contradiction.

Iterate the allowed deletion until only the protected singleton remains. Reversing this chain gives a path of labeled additions from \(d+i\) to the top, all of whose ranks lie between one and \(q\) and never increase. A path exists for every choice of the protected label. Its order may depend on that choice.

## Coordinate projections of the cubes

For each such \(d\), retain one increasing \(k\)-tuple \((s_1,\ldots,s_k)\) of labels of exact singleton rank. Group these configurations by their nonnegative integral top \(t=d+\sum_i s_i\). At fixed \(t\), the tuple determines \(d\), so the \(k\)-tuples form a finite set \(\mathcal C_t\) with one member for each retained configuration at that top.

The projection deleting coordinate \(i\) is determined by a path of \(k-1\) labeled additions ending at \(t\), starting at \(y=d+s_i=t-\sum_{j\ne i}s_j\) and adjoining the other \(k-1\) labels in an order furnished by protected deletion. Every rank on this path is in \([1,q]\), and ranks never increase. Let \(P_t\) be the number of all such labeled paths with labels at most \(X\), starting at a positive integer at most \(kX\) and ending at \(t\). Sorting the path labels recovers all retained coordinates in their original increasing order, so every one of the \(k\) projection images has size at most \(P_t\). There are \(O_{H,k}(M(X)^q)\) possible starting amounts. At a point of rank \(r\), each allowed next label is in the rank-\(r\) bad-partner set, of size at most \(L(X)\). Thus \(\sum_t P_t=O_{H,k}(M(X)^q L(X)^{k-1})\).

By the discrete Loomis–Whitney inequality, \(|\mathcal C_t|^{k-1}\le\prod_{i=1}^k|\pi_i\mathcal C_t|\le P_t^k\). Summing the resulting powers gives
\[
 \sum_t|\mathcal C_t|\le\sum_t P_t^{k/(k-1)}
 \le\left(\sum_t P_t\right)^{k/(k-1)}
 \ll M(X)^{q k/(k-1)}L(X)^k.
\]
Because \(q=H-1\) and \(k=H+1\), the exponent on \(M(X)\) is \(H-1/H\). The upper bound is \(O(X^{1-1/H^2}\log^{O_H(1)}(2X))=o(X/L(X))\), contradicting the lower bound from the signed strip.

This excludes any bounded-rank profile satisfying inputs 1–3. In combination with the previously derived profile and first-binary-departure reduction, it is a proposed paper proof for the general source problem. The argument above does not require an exact \(B_H\) property, a uniform bound on the multiplicity of exceptional \(H\)-sums, the sunflower theorem, or a conjectural stability result.

The earlier version containing a finite Ramsey argument is preserved in [the initial proof](history/NEGATIVE_OFFSET_RAMSEY_ARGUMENT.md). Both versions use the same signed-strip lower bound.
