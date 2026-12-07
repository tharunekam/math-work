# Testing the entire cyclotomic factors at the Fermat base

Let \(N=\Phi_d(3)\) and \(d>1\). The following conditions narrow the quartic-plus-one search before any large integer arithmetic.

* For \(r=\operatorname{rad}(d)\) and \(m=d/r\),
  \[
  v_3(N-1)=m,\qquad (N-1)/3^m\equiv-\mu(r)\pmod3 .
  \]
  Indeed \(\Phi_d(X)=\Phi_r(X^m)\); the product of \((1-X^e)^{\mu(r/e)}\) over \(e\mid r\) gives \(\Phi_r(X)=1-\mu(r)X+O(X^2)\) as a formal expansion at zero. If \(N-1\) is a fourth power, then \(4\mid m\) and \(\mu(r)=-1\). Equivalently \(8\mid d\) and \(d\) has an odd number of distinct prime factors.
* Pure powers of 2 and indices with exactly one distinct odd prime are settled for the registered existence problem in the accompanying repunit proof. The remaining indices therefore have an even number, at least two, of distinct odd prime factors.
* At any of these remaining indices, if \(N\) is composite then \(3^{N-1}\equiv1\pmod N\) holds exactly when \(\gcd(d,N)=1\). To see this, \(N\mid3^d-1\). Every prime divisor \(q\) outside \(d\) has order exactly \(d\) and is \(1\bmod d\), by the separability and primitive-root factorization of \(X^d-1\) over \(\mathbb F_q\). Thus if \(\gcd(d,N)=1\) one has \(d\mid N-1\). For the converse, \(N\) is odd: \(\Phi_d(3)\equiv\Phi_d(1)=1\bmod2\) at a non-prime-power index; the value at 1 follows from the same divisor product by taking its limit. If an odd \(q\mid d\) also divides \(N\), write \(f=\operatorname{ord}_q(3)\). The valuation formula \(v_q(3^{fj}-1)=v_q(3^f-1)+v_q(j)\), followed by inversion over divisors in \(3^n-1=\prod_{u\mid n}\Phi_u(3)\), shows that \(d=fq^i,\ i\ge1\), and \(v_q(N)=1\). Explicitly, after the factor at \(f\), the increment \(v_q(j)\) is the sum of one over positive powers of \(q\) dividing \(j\). Since \(f\mid q-1\), this exceptional prime must be the largest prime dividing \(d\), so it is unique. A composite \(N\) consequently has at least one further prime divisor of order \(d\), forcing \(d\mid N-1\) in a passing case. However the complete factorization would give \(N\equiv q\pmod d\), where \(1<q<d\). This rules out the exceptional-prime case.

The checker enumerates every remaining index in its stated range. For each test prime \(q\equiv1\bmod4\) with \(\operatorname{ord}_q(3)\nmid d\), no denominator in the cyclotomic divisor product vanishes modulo \(q\). It evaluates that product with exact modular integers, and excludes the index if the resulting \(N-1\) is outside the precomputed fourth powers modulo \(q\). Each reported first-obstruction count has a different assigned index set. The direct large-integer fallback constructs \(\Phi_d(3)\) and checks the integer fourth-root bracket if an index passes every modular test. Independent exact evaluations for small indices check the valuations, signs and modular residues. Run `node cyclotomic-search.cjs` to regenerate the census.

This search addresses the entire value \(\Phi_d(3)\). A divisor of a cyclotomic value, or a product of selected prime divisors from different indices, can still produce a witness to the original problem.

Through index 200000000, 12494007 eligible indices received 33898788 exact modular tests. Each index was rejected by a fourth-power residue obstruction. This concerns whole cyclotomic values only.
