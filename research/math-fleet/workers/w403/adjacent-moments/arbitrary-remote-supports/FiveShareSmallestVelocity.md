# Five velocity classes force a common smallest unit

Consider the polynomial identity between the ordinary and exceptional factorial moments obtained from an arithmetic collision ray in the adjacent-support problem of @kamijyojapan. Let $u_1<\cdots<u_5$ be its five distinct positive velocities across the two sides. Each nonempty class may have arbitrary multiplicity and integer offsets, distinct within that class on each side. Both sides may have arbitrary fixed bases of positive exponents.

**The smallest velocity divides each of the other four.** More precisely, if $u_1$ differs from the gcd of the five velocities, some polynomial coefficient already differs by degree $4u_5$. This second statement applies to a truncated coefficient identity and preserves the same fixed bases.

Divide by the common gcd in the velocity coordinate. For primitive minimum greater than one, the [five-speed atom theorem](FiveSpeedAtoms.md) and its degree cutoff reduce the problem to 4,198 two-atom spectra. Their atoms $a,b$ satisfy $2\le a\le4$ and $a<b$. The degree $a+b$ must itself be a velocity. The [transverse rectangle calculation](TransverseRectangles.md) excluded 3,140 of these spectra, and the three remaining cases with $b\ge17$ were excluded by the original one-coordinate solver. All those tests occur by degree $4u_5$. In fact each rectangle uses degrees at most $Na+b$ with $N=\min(17,b-1)$. For $b\le17$, $(b-1)a+b\le4(a+b)$ follows from $b(a-3)\le5a$. For $b\ge18$, $17a+b\le4(a+b)$ follows from $13a\le3b$. In both cases $a+b\le u_5$.

The remaining 1,055 spectra were all checked through degree $4u_5$ using [the same five-class modular verifier](verify-five-spectrum.cjs). It enumerates every rational slope of an earliest mark, permits independent fixed-base and moving masks on both sides, and retains every high-word parity consistent with the coefficient equations. Every phase has an empty final frontier.

| Primitive minimum | Spectra | Slope phases | Modular systems |
|---:|---:|---:|---:|
| 2 | 695 | 34,506 | 4,520,168 |
| 3 | 237 | 11,144 | 1,802,183 |
| 4 | 123 | 7,566 | 1,213,513 |
| Total | 1,055 | 53,216 | 7,535,864 |

The largest frontier had 1,668 states and the largest closing precision was 32 bits. [The per-spectrum ledger](five-two-atom-spectra.csv) retains exact counts and order-sensitive checksums of phase depths and state counts. [The replay](verify-five-two-atoms.cjs) independently regenerates the inputs from the structural enumeration and the earlier rectangular tests, runs each coefficient proof, and compares the exact ledger row. Use `node verify-five-two-atoms.cjs` for all rows or, for example, `node verify-five-two-atoms.cjs 0 6` for one of six disjoint shards.

In a profile with more classes, write $u_1<\cdots<u_6$ for its first six velocities. If some member of the first five fails divisibility by $u_1$, then $u_6\le4u_5$. Indeed a later mark of velocity above $4u_5$ cannot enter any coefficient used by the proof. Together with the earlier four-class result, this gives $u_6\le1024u_1$ under that hypothesis. Primitive minimum-one spectra and the unrestricted registered residuals remain open. This supplement concerns necessary conditions for nonconstant collision rays. The signed registration is [receipt 52181](https://www.lefttosolve.com/r/52181).
