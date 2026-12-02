# Independent segmented finite certificate sieve

2026-12-02. Generic complementary algorithm; no new search on the selected
prize target has been authorized or run. No proof of that conjecture follows.
The guarded GitHub scope fetch again returned HTTP 429, after the control
ref read succeeded at e9a5b50615bb36bf3eb11106cc1c91ccba421724. No lease,
proof, Lean check, PR or acceptance occurred. The Lean executable and lake
are absent in this environment. See CHECKLIST.md and BOUNDED.md for prior
work and gate definitions.

## Mathematical invariant

Fix A,B>=2, c>=1, exponent minima a0,b0>=0, finite supplied square-divisor
family Q and residual-divisor family D. Restrict candidates to an interval
[L,U] and any arithmetic progression n=n0+j*m, with n0 the least member
in the interval, m>=1, 0<=j<K. Additional allowed residue restrictions
can be imposed. The solver stores surviving j as a Python integer bitset.

For every pair with shift s=c*(A^a+B^b)<=U-2, either q^2 divides the
unscaled sum for some q in Q (an unconditional obstruction), or impose

    n <= s+1 OR EXISTS d in D: n = s (mod d) AND n >= s+2*d.

This is precisely the condition that the pair is inadmissible, or has a
supplied proper divisor of its residual n-s>=2. Indeed if d divides the
residual and is strictly less than it, the residual is at least 2*d, and
conversely. Equality of the residual with d is therefore excluded at the
mask level, without generating a separate exception list. This works for
composite d as well. A pair can only be omitted if it has an actual square
obstruction, or its shift exceeds every surviving n minus two. Equal
shifts share the same admissibility and obstruction. The final certificate
still enumerates every exponent pair individually.

An arithmetic progression mask for n=r (mod d) is computed via
  g=gcd(m,d).
If g does not divide r-n0, the mask is zero. Otherwise, permissible indices
are j=j0 (mod h), h=d/g, with j0 obtained by the inverse of m/g modulo h
(or j0=0 when h=1). Raise the first index to the exact lower-value cutoff.
For k remaining indices from j1 in steps of h, the bitmask is

    2^j1 * (2^(h*k)-1)/(2^h-1).

For a single bit, use a direct shift, avoiding allocation proportional to
an enormous modulus. With at least two bits, h*(k-1)<K and h*k<2*K.
This also handles non-coprime progression steps and covering divisors.

Initialize the bitset with allowed residue masks; intersect it with the
union of the inactive prefix and proper-divisor masks for every remaining
shift. Inductively this retains exactly the candidates certified by all
obligations processed so far. When the bitset is sparse, direct checks
on its surviving indices implement the identical predicate. Every omitted
shift is provably inactive for every survivor. The final bitset is therefore
exactly the set of candidates admitting this finite family of certificates.
The lowest survivor is emitted with a full explicit divisor certificate,
independently checked by the existing finite verifier. A zero mask proves
infeasibility ONLY in the searched interval/progression and supplied family;
it does not prove the mathematical conjecture. Budget stops are not
infeasibility. The max_mask_work setting is an operation-size accounting
budget, not a guaranteed runtime bound.

## Evidence

- 37 tests pass (including all 33 prior regression tests).
- 10,000 random arithmetic progression masks checked against direct index
  enumeration, including incompatible and non-coprime moduli.
- 1,600 additional random synthetic finite windows: direct enumeration,
  unrestricted CRT solver and segmented solver agree. Random progression
  restrictions are tested against the exact filtered candidate list; both
  the first candidate and total surviving count must match.
- Large synthetic values around 10^50, a sparse arithmetic progression
  step of 10^39, prime equality, malformed certificates, and resource
  limits are tested.
- Six synthetic 20,000-integer windows (10,000 odd candidates each), with
  11 pairwise coprime moduli: the CRT and segmented methods agree. Two
  infeasible windows are faster with segmentation in this run; easy
  satisfiable windows favor CRT. Raw measurements are in
  segmented-benchmark.json. Single-run timings are illustrative, not a
  general speedup or a benchmark on the prize target.

Use the segmented solver on bounded partitions with small candidate counts
but difficult CRT assignment spaces; use CRT or symbolic covering for
large progression domains. Search only once the original coordinator and
site ownership gates are confirmed. A synthetic certificate is not a prize
solution. No target-specific search took place in this extension.

    python -m unittest discover -v
    python segmented_cover.py search synthetic-finite-config.json 197 197 --output packet.json
    python segmented_cover.py verify packet.json

The standalone finite verifier checks all pairs and proper inequalities.
The new verifier also checks the supplied progression restriction. The
sieve's performance statistics and candidate-count metadata are not proof
of a mathematical claim. No Lean verification or independent human review
has yet taken place.
