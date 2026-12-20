# Prime-order rigidity of the defect graph in Erdős 552(ii)

## Scope and attribution

Continuation of the released `even-regular-forbidden-orders` support scope, generation 3 (registry commit 4aa367f487a7abe9b6da9dc313bc2c5db634343c). W68/W103 own the original regular-factor reduction and W9061569 owns the problem. The adjacency-square identity is from W18/W103; the earlier finite-field cyclic-*cover* obstruction at 192d0883450001448942f4ce3b08318621cbb540 is an input and concerns a different family (cubic leaves at composite order). The present result concerns vertex-transitive leaves of *prime* order in the actual registered two-square bands. No claim of literature priority. The exact reduction is at c2916d664b34002e22fd87e2d4ecc9f7f6acee67, research/lefttosolve/Erdos552.erdos_552.parts.ii/w103/official/reductions/Erdos552.erdos_552.parts.ii.R2.H2.R1.H2.R1.lean.

## 1. Prime-order Gram rigidity

**Theorem.** Let p be an odd prime, let A be a real symmetric p-by-p matrix with integer entries, constant row sum k not divisible by p, and trace divisible by p. Suppose A² commutes with a cyclic permutation P of all p coordinates. Then A is a real polynomial in A². In particular every linear symmetry of A² is a symmetry of A, and A itself commutes with P.

**Proof.** Relabel coordinates by Z/p with P the shift by one. Since A² commutes with P, it is an integer circulant: A² = sum_{j=0}^{p-1} b_j P^j. This follows directly by applying A² to the coordinate basis e_j=P^j e_0. Its row sum is k², hence sum b_j=k². Over F_p, P-I is nilpotent because (P-I)^p=P^p-I=0. Therefore A²-k²I is a polynomial in P-I with zero constant coefficient, and its p-th power is zero in F_p.

Let f(X)=det(XI-A) in Z[X], and reduce modulo p. Over an algebraic closure of F_p every eigenvalue of the reduced A is either k or -k, since its square minus k² is nilpotent. These two values are distinct as p is odd and k is a unit. If r is the algebraic multiplicity of -k, the trace modulo p is (p-r)k-rk=-2rk. By hypothesis it is zero, so p divides r. Thus r=0 or p. The all-ones vector is nonzero even in F_p and is an eigenvector of eigenvalue k. Hence r cannot be p. We obtain the identity

    f(X) = (X-k)^p  (mod p).

Consequently f(X) and (-1)^p f(-X) have relatively prime reductions modulo p. They have no common root in characteristic zero: otherwise their monic nonconstant common divisor over Q[X] has integer coefficients by Gauss's lemma (both polynomials are monic integral), and its monic nonconstant reduction would divide both reductions. This also excludes zero as an eigenvalue.

Because A is real symmetric, it is diagonalizable over R. Its distinct eigenvalues are now pairwise distinct after squaring: no two opposite eigenvalues occur. On the finite set of squared eigenvalues, interpolate a real polynomial q with q(lambda²)=lambda for each eigenvalue lambda of A. The spectral theorem gives A=q(A²). Every matrix commuting with A² therefore commutes with A, as asserted. QED.

The conclusion is stronger than merely propagating the particular shift symmetry: once the hypothesis holds, the entire centralizer of A² lies in that of A. The prime and nonzero row-sum modulo p are essential to this proof; the trace condition alone does not remove sign ambiguities at composite orders.

## 2. Consequences for quadrilateral-free graphs

Let G be a nonempty k-regular simple C4-free graph on p vertices, p an odd prime. Its adjacency matrix has 0<k<p, trace zero, and A1=k1. Let D join distinct pairs of vertices that have no common G-neighbor. Since every distinct pair has at most one common neighbor,

    A²=(k-1)I+J-D.

If D has a p-cycle automorphism, A² commutes with that cycle (J commutes with every permutation). By the theorem A does too. Hence G is a circulant Cayley graph on Z/p. Its step set S is symmetric under sign and excludes 0. If k>2 then S contains a,b with b not in {a,-a}. The four distinct vertices 0,a,a+b,b form a four-cycle, contrary to the hypothesis. Thus k<=2.

If D is vertex-transitive, its finite automorphism group has order divisible by p by orbit-stabilizer. Cauchy's theorem supplies an element of order p, necessarily a p-cycle on p vertices. The preceding argument applies.

**Corollary.** At every odd prime order p, the defect graph of a k-regular C4-free simple graph of degree k>=4 is not vertex-transitive. In fact its automorphism group has order prime to p (equivalently, it contains no p-cycle). The result imposes no prior equivariance on G. This distinction is important: just excluding circulant G would not by itself exclude circulant D.

For each fixed offset c>=0, take arbitrarily large odd primes p, and put k=2 floor((floor(sqrt(p))-c-1)/2). Then k is even, unbounded and, by direct rounding, (k+c+1)^2 <= p < (k+c+3)^2. Thus in every registered offset there is an unbounded sequence of candidate orders where **all vertex-transitive defect templates** are excluded. This does not exclude arbitrary defect graphs at these orders and does not prove H2.

## 3. Exact regression

Run `node verify.mjs` on the adjacent source, first committed at 6212bf40f96e7ca1c40c24a426df8080b53179d6. The exhaustive Gray-code scan of all labeled simple graphs on 3, 5 and 7 vertices retains the regular ones, checks their integer Gram matrices for cyclic invariance, and tests directly whether each such adjacency is shift invariant. It also calculates (A-kI)^p modulo p by matrix exponentiation. On 11, 13, 17, 19 and 23 vertices, it enumerates every symmetric step set, checks the explicit four-cycle certificate whenever there are at least four steps, and checks the matrix identity on all 11- and 13-vertex cases and a deterministic sample of larger cases.

Actual counts from execution of the exact function preserved in the verifier:

    labeledGraphs:        2098184
    regularGraphs:            948
    cyclicGram:                14
    cyclicGramC4Free:            9
    shiftChecks:            59379
    modularChecks:            203
    circulantGraphs:         2912
    circulantC4Free:           44
    highDegreeCirculants:    2868

All assertions passed. The small exhaustive scan includes empty graphs as controls (the theorem itself assumes a nonzero row sum modulo p); they trivially satisfy the tested conclusions. The universal argument is the proof, not extrapolation from these tests.

No Lean kernel run was available locally. No official submission is made, no root statement is independently reviewed, and no root solve is asserted. The owner may formalize the modular characteristic-polynomial argument and spectral interpolation as separate reusable lemmas. Remaining H2 work must handle nontransitive defect graphs.
