# How frequently the next ordinary row represents the four obstructed classes

Fix a finite set \(S\subseteq\{2,3,\ldots\}\) of ordinary indices, a class \(a\) modulo a fixed even \(K\), and \(P=\mathrm{lcm}(6,\pi_F(K))\). Count
\[
g_S=\#\{(s,j):s\in S,\ j\bmod P,\;F_s\text{ or }F_j\text{ odd},\;\gcd(a-F_s-F_j^2,K)=1\}.
\]
Let \(H=H(X)\to\infty\) with \(\log H=o(\log X)\). The number of distinct \(X<n\le2X,\ n\equiv a\bmod K\) admitting an A154258 witness with \(s\in S,\ n-p\le H\) satisfies
\[
N(X,H)\sim\frac{g_S}{2P\varphi(K)\log\phi}\frac{X\log H}{\log X}
\quad\text{when }g_S>0.
\]
For \(g_S=0\) the count vanishes for large \(X\). A proportion tending to one of the represented inputs has just one such witness. Conditional on success, the good ordinary-index and squared-phase entries are asymptotically equidistributed, independently of \(\log(n-p)/\log H\), which is uniform on \([0,1]\).

For each fixed \(s\), the upper cutoff on \(t\) is \((\log H)/(2\log\phi)+O_S(1)\). Count the eligible phases and apply the fixed-modulus prime number theorem uniformly over shifts \(h\le H\). For the second factorial moment, apply the translated squared-sequence estimate in [RECTANGULAR-INDEX-WINDOWS.md](../../analysis/RECTANGULAR-INDEX-WINDOWS.md) with \(O_S(1)\) groups and \(D=O(\log H)\). It gives \(O_S(X(\log H)^2/\log^2 X)\) for distinct shifts. Coincident shifts erase only \(O_S(1)\) pairs since the gaps between successive Fibonacci squares tend to infinity and the set of ordinary terms is fixed. Both errors are little-o of the first moment. Replacing \(H\) by \(H^u\) for \(0<u<1\) and fixing one admissible phase proves the distribution law.

In the four progressions below the earlier ordinary rows have been eliminated over entire Fibonacci periods, including prime equalities. On odd inputs an even ordinary Fibonacci value is inadmissible: an odd prime would then require an even squared Fibonacci number, violating the original parity condition. Hence the indicated next index is the least ordinary index of any representation whenever it represents an input. The number of such inputs with that next row and \(n-p\le H\) is asymptotic to \(X\log H/(d\log\phi\log X)\).

| Input class | Modulus | Least ordinary index | First good squared index | Good squared phases / period | d |
|---:|---:|---:|---:|---:|---:|
| 1230386 | 1647030 | 4 | 3 | 64 / 240 | 2376000 |
| 27922217 | 67528230 | 5 | 2 | 88 / 240 | 69120000 |
| 906572790 | 1046820390 | 5 | 24 | 24 / 720 | 10948608000 |
| 131006938924744339 | 461469857384874030 | 7 | 5 | 80 / 480 | 999012306124800000 |

For example, \(H=\exp(\sqrt{\log X})\) gives asymptotic \(X/(d\log\phi\sqrt{\log X})\) in each row. A fixed power deficit window \(n^\alpha<n-p<n^\beta\), with \(0<\alpha<\beta<1\), contains a representation with that least ordinary index for a positive proportion of each sufficiently large dyadic interval. Indeed its first moment is \(\gg X\) and the preceding second moment is \(O(X)\). The constants depend on the fixed progression and window.

For a finite ordinary-row set there is also an exact sparse alternative without a deficit cutoff. When \(g_S=0\), all possible prime summands divide \(K\). Group the possible translations by the distinct integers \(c=p+F_s\) with \(p\) an odd prime dividing \(K\). Let \(J_c\) be the union of squared-index phases giving admissible representations in class \(a\) for that translation. Then the number of represented inputs up to \(X\) equals
\[
\frac{\sum_c |J_c|}{2P\log\phi}\log X+O_{S,K}(1).
\]
Different translations or distinct square indices collide finitely often because consecutive square gaps diverge. An empty phase union gives zero representations. For the one-row prime-plus-square classifications, the exceptional prime 20641 contributes \(1/(120\log\phi)\) times \(\log X\) in each of its two exceptional classes. For prime 31 the two even classes contribute \(1/(60\log\phi)\) each and the two odd classes \(1/(120\log\phi)\) each. Every nonexceptional supported class has the dense or small-deficit alternatives above. The four coefficients and six exceptional counts concern different input progressions, not all integers.
