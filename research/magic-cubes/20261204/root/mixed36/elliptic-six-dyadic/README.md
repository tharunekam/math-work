# Exact dyadic classes on the three genus-four covers

**All 64 archived Kummer masks are soluble over \(\mathbf Q_2\) on each twist in the local test \(\delta z^2=k v^3-\beta\), \(z\in K_2\).** Only two local square classes occur. Although the test alone excludes no mask, it determines the allowed valuations and units of \(v\) from its mask.

Use \(r=4222483867,\ R=4r,\ N=216r,\ m\in\{342,5208,N\}\) and \(k=12N/m\). The field and the representatives are those of the [cubic-field descent](../elliptic-six-descent/README.md). The bit vector \((e_1,\ldots,e_6)\) uses the ordered points with \(M=(342,5208,618,11742,12696,15000)\). Set
\[
 \chi=e_1+e_2+e_4+e_5+e_6\pmod 2 .
\]
For nonzero \(v\in\mathbf Q_2\), write \(s=v_2(v)\), \(w=2^{-s}v\in\mathbf Z_2^\times\). The following are necessary and sufficient for the local auxiliary square equation for that mask:

| \(m\) | \(s=0\) | \(s=-2,-4,-6,\ldots\) |
|---|---|---|
| \(342\) | \(\chi=1\) if \(w\equiv1\bmod4\), and \(\chi=0\) if \(w\equiv3\bmod4\) | \(\chi=0,\ w\equiv1\bmod8\) |
| \(5208\) | \(\chi=1,\ w\equiv1\bmod8\) | \(\chi=0,\ w\equiv1\bmod8\) |
| \(N\) | \(\chi=1,\ w\equiv3\bmod8\) | \(\chi=0,\ w\equiv3\bmod8\) |

No other valuation is possible, and \(v=0\) gives no solution. In particular, for \(\chi=0,1\) respectively one can take \(v=3,1\) at \(m=342\); \(1/4,1\) at \(m=5208\); and \(3/4,3\) at \(m=N\). These are local witnesses.

## A finite square test

Write \(K_2=\mathbf Q_2(\eta)\), \(\eta^3=R\), put \(\pi=\eta^2/2\), and note that
\[
 \pi^3=2r^2,\qquad \eta=\pi^2/r,\qquad \beta=108\eta^2=216\pi .
\]
The polynomial for \(\pi\) is Eisenstein. Normalize \(v_\pi(\pi)=1\), so \(v_\pi(2)=3\). In \(a+b\pi+c\pi^2\) the valuations of the three nonzero summands are pairwise distinct modulo three. It follows that the ring of integers is \(\mathbf Z_2[\pi]\). Units modulo \(\pi^7\) have coordinates \((a\bmod8,b\bmod4,c\bmod4)\) with \(a\) odd. Multiplication uses \(\pi^3=2r^2\), where \(2r^2\equiv2\bmod8\).

An element is a square if and only if its valuation is even and the unit after removing that power of \(\pi\) is a square modulo \(\pi^7\). Sufficiency follows by Hensel's lemma applied to \(x^2-u\): at a unit approximation the derivative has valuation 3, while the error has valuation at least \(7>2\cdot3\). Squaring the 64 unit residues gives just
\[
 (1,0,0),\quad (1,2,2),\quad (1,2,1),\quad (5,0,3).
\]
In particular \(\gamma=[1-54\pi]\), with representative \((1,2,0)\), is nontrivial. The unit \((5,0,1)\) has class \(\gamma\), since its product with \((1,2,0)\) equals the square residue \((1,2,1)\).

## Valuation regimes

All 64 \(\delta\)'s have square norm. This follows already on each generator from \(\mathrm N(U_i-\beta)=V_i^2\). Clearing a square rational denominator has no effect. Put \(U=kv^3=2^\ell u\) where \(u\) is odd. Square norm for \(U-\beta\) is equivalent to
\[
 V^2=U^3-432N^2,\qquad
 (V/(12N))^2=U^3/(12N)^2-3.
\]
Here \(v_2((12N)^2)=10\). The case \(U=0\) gives the nonsquare unit \(-3\) after scaling. If \(\ell\ge5\) the right side of the second equation is \(5\bmod8\), so it is impossible. If \(\ell\le2\), then \(V^2/U^3=1-432N^2/U^3\equiv1\bmod8\). Thus \(U\) must be a square in \(\mathbf Q_2\), equivalently \(\ell\) even and \(u\equiv1\bmod8\). The remaining odd valuation \(\ell=3\) gives \(v_2(V^2)=9\) and is also outside all three twist congruences. At \(\ell=4\) the right side of the second equation is \(1\bmod8\), for every odd \(u\).

For \(\ell\le1\) the factor \(1-\beta/U\) differs from 1 by valuation \(10-3\ell\ge7\) in \(K_2\). Thus every norm-admissible \(U-\beta\) has trivial square class. At \(\ell=2\), dividing by the square 4 gives \(u-54\pi\) with residue \((1,2,0)\), hence class \(\gamma\). At \(\ell=4\), division by the square \(\pi^{10}\) gives
\[
 (16u-216\pi)/\pi^{10}=-27/r^6+u\pi^2/r^8.
\]
Its residue is \((5,0,u\bmod4)\), hence class \(\gamma\) for \(u\equiv1\bmod4\) and the trivial class for \(u\equiv3\bmod4\). This treats all valuations and determines sufficiency through the finite square test.

For the six generators the local classes in order are \(\gamma,\gamma,1,\gamma,\gamma,\gamma\). The program also forms all 64 exact products in the global \(\eta\)-basis and checks each independently by dyadic normalization. Therefore a product has class \(\gamma^\chi\). Finally the three values \(k=12N/m\) have valuations \(4,2,2\), with odd parts \(1,1,3\bmod8\), respectively. Substituting \(\ell=v_2(k)+3s\) and \(u=(2^{-v_2(k)}k)w^3\), using \(w^3\equiv w\bmod8\), gives the table.

The standalone replay can also check the exact equality of its generated representatives with the archived file:

~~~sh
node check.cjs ../elliptic-six-descent/result.json > replay.json
cmp result.json replay.json
~~~
