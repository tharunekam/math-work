# Exceptional-prime denominator tests for A087597

The original question asks whether infinitely many triangular numbers have triangular decimal adjacent-digit difference. For fixed affine indices with a positive rational-square leading endpoint, this checkpoint excludes every reduced input denominator of the form \(d=3^hQ\), \(h\ge0\), **when the largest prime dividing the input and output denominators together is \(Q=56{,}598{,}313\)**. A larger prime in the output denominator leaves even an input of this form outside the exclusion. Other input denominators at the same joint maximum also remain open in this checkpoint. The registered infinitude question remains open. [Original sequence](https://oeis.org/A087597) · [Earlier affine results](AFFINE_FRONTIER.md) · [Prior archive merge receipt](affine-publication-receipt.json)

## Why the test sees the output denominator

Write the triangular index as \(n=(a10^k+b)/d\) with \(a>0\), \(d>1\) and \(\gcd(d,10a)=1\), on a phase where \(n\) is an integer. If \(T_n=n(n+1)/2\), the leading decimal value is \(U=a^2/(2d^2)\). Let \(\Gamma(U)\) denote the limit of \(D(T_n)/10^{2k}\), where \(D\) reads absolute differences of consecutive decimal digits. If \(8\Gamma(U)\) is a positive rational square, the part of its reduced denominator coprime to ten has the form \(e^2\). The input tail after the first decimal digit has reduced denominator \(d^2\). Reading differences around one full cycle gives an output cycle whose period divides the input period. The earlier order argument gives the joint lower bound \(\max\{p:p\mid de\}\ge Q\). The following results examine equality under the stated restriction on \(d\). [Prime-order descent](affine-positive/prime-order-descent.md) · [Exceptional-prime orders](affine-positive/exceptional-support.json)

## Two complete orbit calculations

When \(d=Q\) or \(3Q\) and the joint maximum is \(Q\), the order calculation gives \(e\mid3Q\). Both input periods equal \(Q-1\). Thus the cyclic difference fraction must be an integer multiple of \(1/(9Q^2)\). Its first 18 digits specify an interval containing at most one such fraction; exact long division tests each surviving candidate against the cycle. Rotation preserves its reduced denominator, and the representatives used cover every eligible reduced numerator. For \(3Q\), the three possible small-component residues modulo nine each require a separate run. [Proof for \(Q\)](affine-positive/exceptional-q.md) · [Proof for \(3Q\)](affine-positive/exceptional-three-q.md)

| Reduced input denominator | Rotation orbits tested | Candidates after 18 digits | Longest match | Full-period matches |
|---|---:|---:|---:|---:|
| \(Q\) | 56,598,313 | 1,630,782 | 24 | 0 |
| \(3Q\) | 169,794,939 | 4,894,102 | 24 | 0 |

For \(d=Q\), a separate proof uses the half-period shift. It replaces each input digit by its nine's complement and preserves all adjacent differences. That forces \(e\mid3\) and a constant cyclic difference digit. After the even number \((Q-1)/2\) of steps, the input digit would then have its initial parity, contradicting complementation. The three CRT classes for \(d=3Q\) are covered by exact computation. Both orbit runs were independently recompiled and replayed. [Prime orbit receipt](affine-positive/exceptional-q-orbits.json) · [Three CRT receipts](affine-positive/exceptional-three-q-orbits.jsonl) · [Independent prime review](independent/affine-exceptional-q-review.md) · [Independent composite review](independent/affine-three-q-review.md)

## Extending the exclusion to every power of three

For a prime \(p\nmid10\), write \(\operatorname{ord}_p(10)\) for its decimal multiplicative order, and let \(v_3\) denote the exponent of three. The three-grid argument gives the symmetric bound

\[
2\max(v_3(d),v_3(e))\le 2+M_3,\qquad
M_3=\max\bigl(\{v_3(\operatorname{ord}_p(10)):p\mid de,\ p\ne3\}\cup\{0\}\bigr).
\]

The decisive case is a shift by \(H\) digit places which rotates the three input tails \(x,x+1/3,x+2/3\) modulo one while leaving their difference word fixed. Preserve the three labels when reading digits. The two-digit prefixes on all 300 decimal cells determine a directed graph with 30 vertices, 60 edges and 21 strongly connected components. Exactly three components contain cycles. Each consists of four digit triples, and a nontrivial rotation takes every one of its triples outside that component. An actual orbit would reach its rotated starting triple after \(H\) places and return after \(3H\), which would put both triples in the same cyclic component. [Three-grid proof](affine-positive/three-grid-cycle-obstruction.md) · [Graph computation](affine-positive/three_grid_cycles.py) · [Graph receipt](affine-positive/three-grid-cycles.json)

At joint maximum \(Q\) the order table gives \(M_3\le5\), so \(d=3^hQ\) requires \(h\le3\). If \(2\le h\le3\), the input period has three-adic exponent at most four. A factor 487 of \(e\) would require exponent five, and 487 is absent from this \(d\). Among the remaining support primes each order has three-adic exponent at most one. The new inequality would give \(2h\le3\), a contradiction. This leaves precisely the two orbit cases above. The graph and its application were independently reviewed, including a separate exact computation on all 300 cell boundaries. [Independent graph and valuation review](independent/affine-three-grid-cycle-review.md)

The archive contains ordinary mathematical proofs and exact finite calculations. The new Lean run, official check, publisher-ready proof and canonical upstream merge fields remain false. [Exact new paths](exceptional-frontier-allowlist.txt) · [Content manifest](exceptional-frontier-manifest.json)
