# Finite integer certificates for the universal rounded graft

The real-interval exclusion for an $m$-site $B_h$ seed can be checked using one integer numerator and one power-of-two denominator. Keep the tag set $S$, its positive differences $D$, and the translation $C$ from [UniversalRoundedPrefixGraft.md](UniversalRoundedPrefixGraft.md). Put $a=|D|$, $d_*=\max(D\cup\{0\})$ and $L=16h(a+1)$. Let $q$ be the smallest power of two at least
$$\max\{1,8a(L+d_*+h)/L^2\}.$$
Among the integers $p\in[Lq,2Lq]$, at least $Lq/8$ certify the all-donor map
$$b\mapsto C+\lfloor pb/q\rfloor.$$
For each $d\in D$ compute $(j,r)=\operatorname{divmod}(qd,p)$. The tests are
$$ (j=0\ \text{or}\ r>qh)\qquad\text{and}\qquad p-r>qh.$$
They say exactly that $|qd-pz|>qh$ for every positive integer $z$. They require no loop over possible donor coordinates or donor sums.

For a fixed $d$, each relevant positive $z$ eliminates at most $2hq/z+1$ candidate numerators. As in the real proof, the sum of their reciprocals is at most 6. Their number is at most $1+(d+h)/L$. Thus the number eliminated altogether is at most
$$12hqa+a(1+(d_*+h)/L)\le 3Lq/4+Lq/8.$$
The tags satisfy $C\le s\le hC$, hence $d_*\le(h-1)C$. Minimality of the power of two gives $q=O_h(1+T/L)$ and $p=O_h(T+L)$. This makes the theorem effective in both the coordinate magnitude and number of old sites. It also bounds the bit lengths of the certificate and the shift. Unbounded denominator or numerator height for fixed $m$ is possible along seeds of growing diameter.

The supplied program constructs $S$ from true old multisets, computes the certificate, and verifies its finite integer test for every $d\in D$. It visits the numerator interval in a cyclic permutation, so it is deterministic and completes even when initial trial numerators fail. The check accepts non-reduced $p/q$; the actual map uses exact integer division. [Verifier](rounded_graft_certificate.py)
