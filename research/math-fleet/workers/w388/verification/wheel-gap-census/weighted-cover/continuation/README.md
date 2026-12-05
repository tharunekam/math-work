# Canonical increments across one fresh prime

Let an odd-length interval [1,N] be covered with primes at most x≥2, using the odd class for 2. For any prime q>x, put q on N+1 and retain the old classes. This covers [1,N+2], since N+2 is odd. If q divides N+1, shift the old residues by two and put q on 2. The old assignments cover [3,N+2]. The new prime covers both 2 and N+3, and 2 covers 1 and N+4, giving [1,N+4]. In both constructions the parity class stays odd, so the witnesses can be iterated. The maximum has precisely the odd-width, odd-parity property by the boundary argument in CanonicalEndpoints.lean.

The staged source proves both witness-level statements and their consequences for Erdos687.Y, using any final bound z≥q. It is awaiting its dependency check and subsequent on-pin compilation. These inequalities are cross-scale lower bounds and do not establish the registered Θ estimate.
