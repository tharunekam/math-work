# Independent local verification on the marked cyclic subgroups

Use the [integral auxiliary models](../elliptic-six-models/README.md). Write \(s=x(Q)=\eta(\eta-h)\), \(Q=(s,y_Q)\), and \(v=x/s\). The program checks all three embeddings of the cubic field into \(\mathbf Q_p\) at each listed completely split good prime, using exact integers modulo \(p^4\). It also verifies the residue-field group orders, the orders \(o_i\) of the three reductions of \(Q\), and every residue of \(n\bmod L=\mathop{\rm lcm}(o_i)\). Agreement of the three reduced projective values of \(v(nQ)\) leaves precisely \(0,1,-1\bmod L\) in every case.

Let \(z=-x/y\) be the parameter at infinity. The program computes \((o_i-1)Q\) by successive affine additions whose denominators are units. To add \(Q\) at the last step, write \(dx=x_- -s\), \(dy=y_- - y_Q\), and set
\[
 F=dy^2-(s+x_-)dx^2,\qquad G=dy(s\,dx^2-F)-y_Qdx^3.
\]
The projective formula \(z(o_i Q)=-dx\,F/G\) involves only a unit denominator, even though \(dx=0\bmod p\). All computed valuations are one. Since \(p\nmid L\), the residue
\(\tau_i=z(LQ)/p\bmod p\) is \((L/o_i) z(o_iQ)/p\bmod p\).

| \(h\) | \(p\) | Ordered roots \(\eta\bmod p\) | \(L\) | \(\tau_i\) | Slopes at \(+Q\) | Pole units |
|---:|---:|---|---:|---|---|---|
| 57 | 1117 | 545, 614, 1075 | 117 | 16, 909, 893 | 1095, 624, 789 | 118, 1059, 10 |
| 868 | 613 | 26, 123, 464 | 63 | 154, 479, 554 | 576, 435, 471 | 161, 390, 362 |

The pole units here are **the reciprocals of \(s_i\tau_i^2\)**. The slopes are \(2y_{Q,i}\tau_i/s_i\). At \(-Q\) their signs reverse. The receipt contains the corresponding controls at \(p=277,541\) as well.

For any nonzero integer \(k\), \(z(kLQ)/(pk)\equiv\tau_i\bmod p\). This follows by the formal logarithm: on \(p\mathbf Z_p\) its linear term is \(z\), the remaining terms have at least one extra power of \(p\) relative to \(z\), and the same holds for its inverse. At \(O\), \(x=z^{-2}+O(1)\). Therefore \(p^2k^2v(kLQ)\bmod p\) equals the displayed pole unit, which differs between embeddings. At \(Q\) the invariant differential \(dx/(2y)\) gives \(x(Q+P)=s+2y_Qz(P)+O(z(P)^2)\), with the opposite slope at \(-Q\). Thus \((v(\pm Q+kLQ)-1)/(pk)\bmod p\) differs between embeddings as well. A rational value gives the same residues in each embedding. Hence \(O,\pm Q\) are the only points of the cyclic subgroup with rational projective \(v\), and \(v=1\) is its only finite rational image. The same leading-term proof works for \(k\in\mathbf Z_p\) in the closure of the cyclic subgroup.

The standalone replay is:

~~~sh
node check.cjs > replay.json
cmp result.json replay.json
~~~
