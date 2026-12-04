# Eight certified prime cofactors at the stopped endpoint

At \(n=1,000,000,000,067,669,741,059,920\), the eight selected shifts pass their actual divisor-count tests. Shift 5 is the first failure. The endpoint is the sole exploratory eight-form survivor in the preserved extension archive `run_10e24_extension_64/chunk_010.tar.gz`.

| Shift \(k\) | 1 | 2 | 3 | 4 | 6 | 8 | 12 | 24 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Actual \(\tau(n-k)\) | 2 | 4 | 4 | 6 | 8 | 8 | 12 | 16 |
| Allowed \(k+2\) | 3 | 4 | 5 | 6 | 8 | 10 | 14 | 26 |

For each listed \(k\), the certificate proves \(q_k=n/k-1\) prime. The verifier checks \(n-k=kq_k\) and \(\gcd(k,q_k)=1\), so \(\tau(n-k)=2\tau(k)\). It also replays the previously recorded eight distinct divisors of \(n-5\), which exceed the budget of seven. This conclusion applies to one already identified endpoint.

The new file `candidate_eight_pratt_certificate.json` gives a complete Pratt–Lucas proof for all eight roots with 43 distinct nodes and 112 prime-factor edges. At each odd node \(p\), the certificate gives a complete factorization of \(p-1\) into smaller certified primes and a witness \(g\). The verifier checks \(g^{p-1}\equiv1\pmod p\) and \(\gcd(g^{(p-1)/r}-1,p)=1\) for each distinct prime \(r\mid p-1\). If \(\ell\mid p\) is any prime, the order of \(g\bmod\ell\) consequently equals \(p-1\) and divides \(\ell-1\). This forces \(\ell=p\) and proves primality inductively from the leaf 2. Complete factorizations were discovered by SymPy and all certificate claims are checked by a Python standard-library verifier.

Run `python verify_candidate_eight_pratt.py` from this directory. The verifier binds the original archive, eight exactly recorded cofactors and earlier shift-5 rejection. It returns `candidate_eight_pratt_receipt.json` on stdout. SHA-256 digests are `f8b011b7474f8abf8c950396975b8b6b5180b197be18ccfdc99aa0c8bc3ca534` for the certificate, `59b2e31ecc17f56c79db16bc51fe12d7272d3a1c15134aa5165e5eb2aed33dd8` for the verifier, and `64fa659ca97509ffd465c65bb7df479366620c8d0681cd6c354357ad6535e1f0` for its exit-zero output.
