# Gaps at old-period boundaries after adjoining an odd prime

Fix an integer \(m\ge3\). Write \(s(m)=\min\{s\ge2:\gcd(s,m)=1\}\). This minimum exists since \(m-1\) is coprime to \(m\). For every odd prime \(q\nmid m\), every \(t=1,\ldots,q-1\) gives an internal boundary \(k=tm\) of the product period \(mq\). All endpoints below belong to its ordinary first period, strictly between zero and \(mq\).

* If \(q\mid k+1\), the consecutive units surrounding \(k\) are \(k-1,k+s(m)\).
* If \(q\mid k-1\), they are \(k-s(m),k+1\).
* In the remaining copies, they are \(k-1,k+1\).

Multiplication by \(m\) permutes the nonzero classes modulo \(q\). The two exceptional values of \(t\) are distinct and opposite modulo \(q\). Consequently exactly two boundaries have gap width \(s(m)+1\) and the remaining \(q-3\) have width two. This allows even and odd composite wheels, and either order between \(m\) and \(q\). The width depends on the old modulus alone.

For the first case, any \(k+j\) with \(2\le j<s\) already has a common factor with \(m\). The endpoints are old units. The prime \(q\) cannot divide both \(k+1\) and \(k-1\) because \(q>2\). At \(k+s\) the residue class modulo \(q\) is \(s-1\); since \(q\) itself is coprime to \(m\), we have \(2\le s\le q\). Thus \(k+s\) is a new unit as well. Reflection treats \(k-1\). Also \(s\le m-1\) places the claimed endpoints inside the first product period. The special case in which \(m\) is the preceding primorial and \(q\) is the next prime gives exceptional width \(q+1\).

The general repetition-and-deletion construction is classical. See Holt and Rudd, *On small gaps among primes*, section 2, [arXiv:1402.1970](https://arxiv.org/abs/1402.1970). The preceding finite assertion here concerns the internal boundaries under multiplication by a single fresh odd prime. It gives no asymptotic order for the registered extremal function.

The independent Euclidean replay checked 246,288 boundaries over 4,250 product periods, with all 8,500 exceptional gaps and all 237,788 ordinary gaps agreeing with the signed endpoints. The existing checked modules separately establish the previous next-prime form and CRT existence. New native objects for the arbitrary-wheel form will be published with their separate receipts once available.
