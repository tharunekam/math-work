# A066888 finite triangular-number intervals

The unchanged official checker accepted `oeis-a066888.R1.H1` at clean head `7e230c3ecec5a1740d5be7467330b8c79c4ad4a6`. The proof establishes that each of the 40 intervals

\[
\left(\frac{n(n+1)}2,\frac{(n+1)(n+2)}2\right],\qquad 1\le n\le40,
\]

contains a prime. It supplies one witness per index. Independent trial division confirmed all forty witnesses, and a separate sieve counted 149 primes across the disjoint intervals. The sibling obligation for indices above 40 remains open in the registered reduction.

The candidate’s only change from base `316ee32131a5389043decd49501d9da9d13763d7` is the 1,337-byte canonical proof, SHA-256 `0d5315187f9d5929a38db07db561dee54da325b6f4d4770ad6322b23731d817d`. The checker exited successfully in 466.152 seconds after testing the root-qualified H1 statement. The named theorem’s axioms were `propext`, `Classical.choice`, and `Quot.sound`. [Clean candidate](https://github.com/tharunekam/open-math-agents/commit/7e230c3ecec5a1740d5be7467330b8c79c4ad4a6)

`verdict.json` is the verbatim checker result. `OFFICIAL-RECEIPT.json` preserves the measured evidence and original receipt hash with portable path labels. `GUARD.json` binds the submitted bytes and the exact extra lines checked by Lean. The three independent review files cover the clean Git commit, all finite cases, and the official receipt.

Run `python3 verify_packet.py` in this directory to verify the file inventory, all witnesses, the guard, and the official verdict. With the candidate commit already available in a local fork checkout, `python3 verify_packet.py --git-checkout /path/to/open-math-agents` also compares the actual Git tree and each pinned checker, catalog and import blob. These commands perform read-only checks. PR submission, remote CI, merge and leaderboard credit have their own evidence.
