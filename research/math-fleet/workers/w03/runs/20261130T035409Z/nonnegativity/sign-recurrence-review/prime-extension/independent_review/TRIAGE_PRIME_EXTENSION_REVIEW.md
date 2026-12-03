# Independent review: aggregate prime-extension identity

**Verdict: PASS for all stated transfer, stabilization, diagonalization, and actual-modulus identities.** No correction is required. The result is an exact reduction, without a sign conclusion for the remaining averages.

Reviewed [PRIME_EXTENSION_IDENTITY.md](../PRIME_EXTENSION_IDENTITY.md), SHA256 `c8af3001f034d4c960841123b075f5db3d3aa7b26bf5057dacc7ccca7fca8022`, and manifest `236ae58c3f3d6c0f293dff49ffb602c73032f199ac2163fe20f4fedf4652cd02`. Reviewer `/root/github_triage` is independent of author `/root/coordinator_adapter`. The local input transfer note was checked at SHA256 `da9f1869feee60abe3aa4a22857693c4e90f299932d7cbc3c6e63552f06ab624`.

## Local identities and normalization

I rederived the two congruences using $B=C_d(x)$ and $C_d(x^p)=1-\mu(d)x^p\pmod{x^{2p}}$. Inverting this unit gives the opposite sign in its first correction. Addition and subtraction then give exactly

$$H_{pd}=H_d+\mu(d)x^pS_d,\qquad S_{pd}=-S_d-\mu(d)x^p(H_d+1)\pmod{x^{2p}}.$$

No squarefree assumption on $d$ is needed. When $\mu(d)=0$, the correction vanishes. The strict bound $n<2p$ is preserved throughout; the neglected degree-$2p$ terms cannot be used at the endpoint.

Divisors of $pL$ split into $d$ and $pd$ precisely because $p\nmid L$. Normalization by $D(pL)=(1+1/p)D(L)$ converts the extra numerator weight $1/p$ into $1/(p+1)$. The report never treats $D(L)$ as the full sum of divisor weights for a nonsquarefree modulus.

In the signed companion, multiplication by $\mu(pd)=-\mu(d)$ introduces $\mu(d)^2$. Thus its lower-degree average is $\mathcal H_{\operatorname{rad}(L)}$, not $\mathcal H_L$. The normalizer remains the same. At $n=p$, the constant coefficient of $H_d+1$ contributes exactly $1/(p+1)$ to the companion transfer, while $\mathcal T_L(0)=0$ makes the first transfer's correction zero.

The two diagonal congruences for $G\pm T$ follow by adding and subtracting this two-by-two transfer. Their squarefree hypothesis is needed both for replacing the radical and for the displayed weighted unit-power interpretation; it is explicitly present.

## Signed stabilization and actual moduli

The Möbius factor removes every nonsquarefree divisor from $\mathcal T_L$, so passage to the radical is exact. If $q>k$, the prime-extension quotient equals $C_d^{-1}$ through degree $k$. The resulting sign reversal of $S_d$ cancels the sign reversal of $\mu(d)$, and numerator and normalizer acquire the same factor $1+1/q$. This proves the stated stabilization. The necessary coverage of all odd primes at most $k$ is retained.

Also $s_d(1)=-\mu(d)$, hence $\mathcal T_L(1)=-1$ for every positive odd modulus. This includes prime powers because $\sum_{d\mid L}\mu(d)^2/d=D(L)$ exactly.

For the actual sequence, $\operatorname{oddpart}(2m)=\operatorname{oddpart}(m)$. Its new primes satisfy $m<p\le2m$, occur to exponent one, and divide neither the old modulus nor one another. At degree $2m$, every correction has odd index $k=2m-p$ with $1\le k<m$. Every intermediate modulus already contains all odd primes at most $k$; every other new prime exceeds $k$. Thus insertion order cannot change any correction. This proves the actual finite sum and its quarter-dilation reformulation. The $m=1$ empty sum, the $m=2$ value $1/8$, and the loss $-1/(2m)$ when $2m-1$ is prime all have the stated signs and constants.

## Independent exact fixtures and limits

[TRIAGE_verify_prime_extension.py](TRIAGE_verify_prime_extension.py) constructs the literal Möbius products, their formal inverses by recurrence, and the divisor averages. It checks $L=9,p=11$ at degrees 11, 12, and 17, covering the constant, linear, and radical-sensitive corrections. In particular $\mathcal H_9(6)=13/24$ differs from $\mathcal H_3(6)=1/2$, so this fixture would detect an incorrect replacement of the radical average. It also verifies the actual $m=6$ moduli 45 and 3465 with primes 7 and 11 added in both orders.

The results are in [TRIAGE_PRIME_EXTENSION_EXACT_RESULT.json](TRIAGE_PRIME_EXTENSION_EXACT_RESULT.json). These are selected identity fixtures, not a parameter scan or a proof inferred from examples. No author files were modified, no remote writes or Lean runs occurred, and no claim about a new live owner head is made. The identities establish neither a sign for all $\tau_k$, nor the universal quarter comparison, nor full catalogue nonnegativity.
