# Protected low binary digits in an odd residue profile

This is a handwritten consequence of the w05 periodic-profile theorem and its Lean-checked rank-step ray. The periodic-profile theorem is a paper premise. Write \(B=2^k\), \(H=\max H_r\), \(H_r=H_0+g(r)\), and \(m=H-H_0\), where \(g(r)\) is the minimum number of exceptional coins in a representation of \(r\bmod p\). The finite exceptional set \(E\) consists of actual denominations not divisible by \(p\). Write \(U(r)\) for the unique minimum exceptional multiset. Suppose \(p>1\) is odd. Every initial power of two through \(B\) is then exceptional.

## Extension at every residue rank

For \(r\bmod p\) with \(j=g(r)<m\), take any set \(I\) of distinct indices satisfying
\[
 |I|\le m-j,\qquad i\le k-H_0-j\ (i\in I),\qquad 2^i\notin U(r)\ (i\in I).
\]
Then
\[
 U\left(r+\sum_{i\in I}2^i\right)=U(r)\uplus\{2^i:i\in I\}.
\]

Choose an arbitrarily large \(x\equiv r\bmod p\) typical for \(x\) and every indicated partial addition. The w05 profile gives \(f(x)=H_0+j\), with exceptional multiset exactly \(U(r)\), and gives the corresponding identifications at the finitely many translates. Append the new bits in decreasing exponent order. At the \(\ell\)-th addition, counting from zero, the current actual rank is \(q=H_0+j+\ell<H\), and the current bit index \(i\) is at most \(k-H_0-j-\ell\). Thus \(2^i,2^{i+1},\ldots,2^{i+q}\) are all actual denominations. The new bit does not occur in the current optimum. If there were no rank rise on this step, the w05 rank-step theorem would bound the entire forward \(2^i\)-step progression by \(q\). Since \(p\) is odd, the progression meets a maximal residue class in positive density. The exceptional set where \(f\) fails to attain its profile has zero upper Banach density. This contradiction forces rank \(q+1\) and, by uniqueness, the exact old optimum with \(2^i\) adjoined. Induction and typicality prove the assertion.

## Counting distinct residue multisets

Starting at the empty zero-class multiset gives
\[
 p\ge\sum_{j=0}^m {k-H_0+1\choose j}.
\]
A stronger bound uses every one-coin exceptional multiset as a starting point. Set \(T=k-H_0\) and let \(D\) consist of the \(T\) powers with indices \(0,\ldots,T-1\). Every subset of \(D\) of size at most \(m\) is a minimum exceptional multiset. For every \(e\in E\setminus D\), so is the union of \(\{e\}\) with each subset of \(D\) of size at most \(m-1\). All the multisets listed are distinct, and distinct minimum multisets must occupy different residues. Thus
\[
 p\ge\sum_{j=0}^m {T\choose j}
       +(|E|-T)\sum_{j=0}^{m-1}{T\choose j}.
\]
Here \(k\ge H_0+m\), so \(T\ge m\), and \(|E|\ge k+1\). For \(m=1\) the bound reduces to \(p\ge1+|E|\), consistent with every nonzero residue being represented by a single denomination. Neither bound excludes all odd periods. No upper bound on \(p\) or absolute size of its exceptional representatives follows from this argument.
