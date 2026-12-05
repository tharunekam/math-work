# Prime-power half-differences through \(10^{14}\)

No distinct positive integers \(A<B\) with prime-power half-difference \(k=(B-A)/2\le10^{14}\) have square \((1+A^2)(1+AB)(1+B^2)\). The assertion has no bound on \(A\) or \(B\). The infinite exclusions for the other prime-power families in `CongruentGap.md` still apply above this cutoff.

## Reducing to a short Pell recurrence

The argument in `CongruentGap.md` reduces any remaining prime-power case to \(k=p^e\) with odd \(e\), \(X=1+AB=k(2r)^2\), and
\[
 m^2=k^2+4kr^2-1,\qquad
 (2r^2-2r+1)(2r^2+2r+1)=4r^4+1=pz^2,
\]
where \(m=(A+B)/2\). The two odd factors are coprime. One is a square and the other is \(p\) times a square.

Three elementary congruences give \(12\mid r\), without an integral-seed hypothesis. If \(r\) is odd, the second equation gives \(p\equiv5\pmod8\), so \(k\equiv5\pmod8\). Then \(m^2\equiv9+4-1=12\pmod{16}\), impossible. If \(r\equiv2\pmod4\), both odd factors are five modulo eight although one is square. Finally, for \(3\nmid r\), the second equation gives \(p\equiv k\equiv2\pmod3\), followed by \(m^2\equiv2\pmod3\). Thus \(p\equiv1\pmod8\) and \(12\mid r\) are necessary for every prime-power solution.

If one factor equals \(v^2\) then \((2r\pm1)^2-2v^2=-1\). All positive solutions \((u,v)\) to the negative Pell equation start with \((1,1)\) and iterate \((u,v)\mapsto(3u+4v,2u+3v)\). For completeness, any solution with \(v>1\) has \(v\ge3\); the inverse map \((3u-4v,3v-2u)\) has both coordinates positive and a strictly smaller first coordinate. Test both \(r=(u\pm1)/2\).

For a given remaining \(r\), let \(O\) be the nonsquare odd factor. Either a coprime decomposition of \(O\) into two nonsquares proves it cannot be prime times a square, or the certificate gives \(O=p h^2\) and proves \(p\) prime. The identity
\[
 k\big((2r)^2-2A\big)=A^2+1
\]
follows by substituting \(m=A+k\). It gives \(A\le 2r^2-1\) and \(k\le(2r^2-1)^2+1\). All odd powers of the given prime up to that bound are tested directly in the equation for \(m^2\).

## Coverage and verification

The kernel-checked inequality in `SymmetricGap.lean` gives \(m\le(3k^4+10k^2+6)/4\le k^4\) for \(k\ge4\). As \(4kr^2=m^2-k^2+1<m^2\), this implies \(r<k^{7/2}/2\). Thus \(r\le5\cdot10^{48}\) covers every prime power through \(10^{14}\). The cases \(k=2,3\) are already impossible at every exponent by the prime-power argument.

The pure Python verifier reconstructs all 127 Pell candidates in this range. Thirty-one survive the modulus check. Twenty-six have two explicit coprime nonsquare factors. The other five supply five prime-power tests, each with a nonsquare \(m^2\) candidate. The small certificate includes a recursive Lucas certificate tree for all nontrivial primality claims. The verifier only uses integer products, residues, greatest common divisors and exact square roots.

```sh
python verify_primepower_gap.py primepower-certificate.json 100000000000000
```
