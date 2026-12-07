# Prescribing four affine lines on the remaining deep source

Fix the old Erdős 203 stripe phases at all 1,431 baseline primes. In the deepest remaining cell with source
```text
k = 804651 + 302400 u + 151200 v
l = 212400 + 302400 v
```
choose **any** four parallel affine lines in the coordinate plane modulo 29. There exists a simultaneous choice of phases at at most 241 fresh ordinary primes so that every nonnegative source pair reducing to one of the four lines has a proper divisor of its term. All of these new primes have both base orders dividing the original scalar period `1145061267962677534909440000`. The construction is compatible with the separate 84,202-prime pencil extension. Each of those earlier primes has a source-coordinate order containing a prime that does not divide the old period, whereas both global orders at every prime used here divide that period.

The four lines specify 116 out of the 841 residue pairs modulo 29. Their direction and offsets may be chosen after the old multiplier phases have been fixed. The new multiplier generally depends on those choices. This controls four of the 29 parallel lines in the named source. The remaining Erdos 203 exponent pairs require additional arguments.

## Construction

For an ordinary prime write $a=2^{302400}$ and $b=2^{151200}3^{302400}$ modulo that prime. The varying part of the term on the source is $a^u b^v$. In an order-$s$ character, the verifier stores its linear functional as $u+dv$, or as $v$ for the vertical case. Its value is taken modulo $s$.

The 26 pure primes have joint order 29 on the source. A choice of phase places one affine line at each such prime. Four distinct offsets in the field of 29 elements have 33 orbits under shifts and nonzero rescaling. A table for all 33 representatives and all 30 directions supplies the phases. In each of the 990 cases at most 16 requested points remain. The map $x\mapsto c x+w$ on the coordinate plane carries the representative to any offset set in its orbit and preserves all prime line directions. The verifier checks complete orbit coverage and evaluates every output phase table.

The 16 independent packets use the other 215 primes. A packet indexed by $h$ uses primes with source order $29h$, where $h$ is one of 2, 3, 5, 7, 11, 13, 17, or 19. Every prime in the packet is assigned the requested point in its 29-coordinate projection. Its $h$-coordinate phase comes from an explicit table of affine lines covering the entire two-dimensional plane modulo $h$. These two choices can be realized together by CRT because 29 and $h$ are coprime. Hence one packet fills an entire missing residue pair regardless of all higher or unrelated coordinates. The verifier checks each packet directly and confirms that no prime is repeated.

All chosen phases give unit residues for the multiplier. CRT extends the old multiplier, and a representative larger than every chosen prime makes each divisor proper. All computations here are exact executable arithmetic; this checkpoint includes no new Lean theorem.

## Reproduction

Run `python3 stripe_720_four_lines.py` in this directory. The concrete example imposes the four offsets 0, 4, 5, 25 for the functional $u+2v$. It closes four of the independently recorded baseline survivors. The least nonnegative CRT representative extending the 1,431 baseline primes has 8,460 digits and SHA256 `189374ca39ed8ecf44ba36522b36bbfee14fa37b70186f312642d970bf26f44e`. The independent 84,202-prime extension is available by a further CRT combination and is excluded from this example's numeric digest.
