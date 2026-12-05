# Prime occupancy in supported proportional Sun windows

The external analytical input is the arithmetic-progression prime number theorem in Chebyshev form. The audited release is PrimeNumberTheoremAnd v4.33.1, Git commit 55270df807213fc3584523d09e0311d7dc073ff5. Its lake-manifest selects Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, the exact dependency revision of the upstream formal conjectures. The theorem chebyshev_asymptotic_pnt states that the sum of log p over primes in a reduced residue a modulo q up to x is asymptotic to x/φ(q). The workflow recompiles the external dependency and prints the transitive axioms under the same pinned kernel.

On a fixed interval [ux,vx], subtract the two weighted counts. Uniform linear asymptotics bound the difference below by (v−u)x/(2φ(q)) for all sufficiently large x. Every log p in the difference is at most log(vx), so the actual number of primes in this window is at least the displayed quantity divided by log(vx).

For a supported Sun class, translate distinct primes by one fixed admissible Fibonacci shift. Choosing a strict interior proportional window absorbs the fixed shift and produces distinct actual represented target integers in the desired input interval. Their prime, parity, both index conditions, exact sum, target congruence and input bounds are all conclusions in the Lean statement.

The original joint-four packet at f7a7867a597ea0d16ff89b7092d7eea402e143cb supplies the two concrete input residues and their common 307-digit modulus. The even class admits (s,t)=(6,8), shift 449. The odd class admits (7,10), shift 3038. The fixed offsets are checked directly against the declared residues and modulus by Nat.gcd. The two concrete width-1/1000 windows here are the original 94.4% and 96.5% cases; the generic theorem applies to any other class once its own reduced seed is provided.

These exact-source modules are staged for full CI. The individual checker results determine the verified status.
