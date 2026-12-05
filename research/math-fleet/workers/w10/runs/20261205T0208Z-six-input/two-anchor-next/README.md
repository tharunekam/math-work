# Two prescribed anchors with a large third coefficient

For each fixed pair \((a,b)=(1,8),(1,5),(3,19),(5,24)\), this packet enumerates every \(10^{11}<c\le10^{24}\) for which \((1+ax)(1+bx)(1+cx)\) is square at two distinct integers \(5\le r<s\le256\). There is no third-anchor or early-input requirement; high fundamental units are not a basis for skipping any anchor pair. The previous W10 inverse box imposed \(a\ge2,\ b\le60,\ r,s\le12,\ c\le10^{12}\). Its narrow intersection with this search is retained in the uniform reported domain.

| Fixed pair | Anchor pairs | Distinct coefficients | Mandatory deep projections, \(c\le10^{18}\) |
|---|---:|---:|---:|
| \(1,8\) | 31,626 | 404 | 220 |
| \(1,5\) | 31,626 | 412 | 225 |
| \(3,19\) | 31,626 | 129 | 66 |
| \(5,24\) | 31,626 | 204 | 101 |
| **Total** | **126,504** | **1,149** | **612** |

Each of the 1,149 models has exactly two positive marks through \(10^6\). A separate GMP implementation enumerated every one of the 1,149,000,000 model–input pairs and recovered the same complete mark lists. Exact anchor pair records, distinct coefficients and ordinates are in `local-screen/<pair>/*.jsonl.gz`. Local deep verification covered four new pilot models and four published controls. The production runner projects every eligible model with \(c\le10^{18}\) through \(10^{100}\); use its completed artifact for the all-model deep result.

## Why the coefficient list is complete

Let \(k_r\) denote the squarefree kernel of \((ar+1)(br+1)\). The two square conditions are equivalent to \(rc+1=k_r u^2,\ sc+1=k_s v^2\) for positive integers \(u,v\). They give \(A u^2-Bv^2=E\) with the initial values \(A=sk_r,\ B=rk_s,\ E=s-r>0\). If \(\gcd(A,B)\nmid E\) the pair is impossible. Otherwise divide all three values by this gcd. For each odd \(p\mid A\) with \(p\nmid E\), it is necessary that \(-EB\) be a quadratic residue modulo \(p\); similarly \(EA\) must be a square modulo each odd \(p\mid B\) with \(p\nmid E\).

The remaining equation is \(U^2-ABv^2=AE,\ U=Au\), with \(v\le\lfloor\sqrt{\lfloor(s10^{24}+1)/k_s\rfloor}\rfloor\). The vendored W10 inverse routine exhausts the positive norm solutions up to this ordinate bound. For nonsquare \(D=AB\), put \(g=\gcd(U,v), M=AE/g^2,\ q=v/g\). Then \((q,M)=1\), and \(z=(U/g)/q\bmod M\) satisfies \(z^2=D\bmod M\). With \(p=(U/g-zq)/M\),
$$
\left|\frac pq-\frac{\sqrt D-z}{M}\right|=\frac{1}{q(U/g+\sqrt D\,q)}<\frac{1}{2q^2}.
$$
Consequently \(p/q\) is a regular continued-fraction convergent, including the case of a negative numerator. The routine enumerates all \(g^2\mid AE\), all modular roots (using \(z=0\) at modulus 1), and all convergents up to the bound. For square \(D\) it enumerates the positive factor pairs of \(AE\) directly. After recovering \(c\), both full square products are checked. Each compressed journal has exactly one record per anchor pair.

## Complete screening through one million

For each fixed pair, the C++ sieve constructs \(k(x)=\operatorname{sf}((1+ax)(1+bx))\) for every input through \(10^6\) using least-prime-factor sieving. A mark requires \(1+cx=k(x)w^2\). Every prime dividing \(k(x)\) divides \(c-a\) or \(c-b\) because it divides \(1+cx\) and at least one other linear factor. Thus \(k(x)\mid H=(c-a)(c-b)\).

The screen groups inputs by the largest prime of \(k(x)\), preserving a separate group for kernel 1. An exact gcd with the product of all group primes and smaller group-product gcds identify every possible group, without factoring the large integer \(H\). Each surviving kernel is checked for exact divisibility into both \(H\) and \(1+cx\). GMP tests the square cofactor and computes the full cubic ordinate. The independent check only uses small-modulus square tests followed by GMP on the full cubic.

## Deep projection and records

For each model, the isolated squarefree class \(d\) of \(1+cx\) divides \(H\). A shared prime with \(c\) is impossible. The other primes of \(c\) yield exact nonzero-square necessary conditions on \(d\). Substituting \((1+ax)(1+bx)=d v^2\) gives
$$
(2abx+a+b)^2-abd(2v)^2=(b-a)^2.
$$
The earlier certified small-pair projection enumerates the CRT and continued-fraction streams for this fixed small norm. Every candidate passes a direct square test against the remaining factor and the original product. Integer factorizations are checked by exact multiplication and proven primality. Above the deterministic 64-bit primality range, the code requires a full \(p-1\) Lucas/Pocklington certificate using recursively certified factors.

All \(c\le10^{18}\) have a mandatory deep projection without a stream or class cutoff. For larger \(c\), at least three marks through \(10^6\) would trigger the same projection, with an explicit optional 65,536-class cap and certificate-failure status. No model in this specified range activates that optional selection. A live plain-text deep journal is present during execution and is compressed only when the stage finishes. An incomplete artifact without a completed summary is partial evidence.

## Hosted command

Use a read-only checkout of the event commit on the W10 research branch. Use one matrix job for each of `1-8`, `1-5`, `3-19` and `5-24`, with at most four concurrent jobs and a 45-minute wall-clock limit. The working directory is `research/math-fleet/workers/w10/runs/20261205T0208Z-six-input/two-anchor-next`. Dependencies are Python 3.10 or newer, SymPy 1.14.0, a C++17 compiler and GMP development headers and libraries (`g++`, `libgmp-dev` on Ubuntu).

```sh
sha256sum -c SOURCE.sha256
python -B driver.py production --pair "$PAIR" --out "$GITHUB_WORKSPACE/results/$PAIR"
```

Use a fresh empty output directory, and always collect its files as the job artifact. The driver records event SHA if running in Actions, hashes the actual source files and checks each per-pair final digest. A standalone validation is `python -B driver.py preflight --pair all --out <empty-directory>`.

The local preflight compared all four published five-mark controls exactly, independently enumerated 1,512 small-box anchor pairs and directly checked every small-box model through \(x=512\). The four control triples are \((1,8,28440881),(1,5,26),(3,19,7858099),(5,24,3749)\). Some control anchors fall outside the new search window. The control tests are separate from the new production census.
