# Independent review of the growing-cutoff lower bound

**PASS.** I reviewed the complete ordinary proof in
`crt-analysis/continuation-0407/GROWING_PRIME_FILTER_LOWER_BOUND.md`,
SHA256 `27a95dedda899e62aaba4374cd62ee5a3dc2b4053c5225fd46e4f8991c00826c`
(9,538 bytes). Its quantitative dependence and all stated quantifiers are
sound. I requested no source changes and performed no numerical scan or
compiler invocation.

The decisive point is that the base-family lower bound has constants
depending only on fixed \(L,p\). For any coprime modulus, the earlier
explicit injections have a digit penalty \(B\le M^2\), including the
binary case and \(M=1\). With
\[
d=\lfloor\log_p(X+1)\rfloor-M^2\ge d_{L,p},
\]
the injection therefore gives the uniform lower bound
\[
\frac{c_{L,p}}{\lambda_p}\lambda_p^{-M^2}(X+1)^{\sigma_p}.
\]
The residue class may vary with the height; no hidden progression-dependent
constant is being reused.

The elementary primorial argument is valid. Every prime \(m<r\le2m\)
occurs exactly once in \(\binom{2m}{m}\), and their product is at most
\(4^m\). Multiplying the dyadic intervals through \(2^k\), with
\(Y\le2^k<2Y\), gives
\[
\prod_{r\le Y}r\le4^{2^k-1}<16^Y.
\]
The full fixed-power constant \(C_L\) deliberately overcounts the small
prime factors, which is harmless. Thus the forcing modulus obeys
\(M_Y^2\le C_L^2 16^{2Y}\).

For the specified cutoff, its maximum with two is eventually inactive,
and \(M_{Y(X)}^2\le C_L^2\sqrt{\log X}=o(\log X)\). The exact height
condition consequently holds eventually. Substitution yields
\[
\frac{c_{L,p}}{\lambda_p}X^{\sigma_p}
\exp\!\left(-C_L^2\log\lambda_p\sqrt{\log X}\right).
\]
This is a uniform proof for a growing filter, rather than an exchange of
limits in the preceding fixed-filter theorem.

Choosing one fixed prime attaining \(\sigma_L\) gives the claimed lower
bound. The unrestricted small-prime error bound supplies the matching
upper logarithmic exponent. The common-height count need not be monotone
when its cutoff grows, and the proof does not assume that it is. The
separate endpoint-cutoff corollary uses only \(Y(n)\le Y(X)\) for
\(n\le X\), so its count lies between the height-filtered count and the
unrestricted one.

The statement correctly claims \(X^{\sigma_L+o(1)}\), rather than a
uniform positive \(\Theta\)-constant. It restricts the failing prime to
\(p<L\), does not control all larger primes, and does not establish full
governor runs or endpoints under actual R4 alignment. All five earlier
notes remain unchanged. This review adds no formal helper or catalog
closure.

The accompanying JSON report records the exact source and dependency
hashes, every proof check, and an optional explicit sufficient height gate.
