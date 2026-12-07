# A 750,032 gap from repacking distinct prime residues

The residue assignment in `gap-750032.json` yields `750031 ≤ Erdos687.Y 105533`. Each of the 750,031 interior sites has an independently verified covering prime. The endpoints 0 and 750,032 survive every assigned class.

The initial 7,000 prime rows come from the 725,076-gap certificate in math-work PR 422. The interval from −12,480 to 737,552 contains 6,937 surviving interior sites after these rows. Among the remaining 3,070 primes, the search selects 2,716 classes covering groups of at least two surviving sites each. The final 354 primes cover the 354 leftover sites separately. A class can cover additional sites already covered by a previous choice. All selected rows preserve both endpoints.

The deterministic generator uses the original `canonical-residues.json` as its sole input. Run `node repack.cjs ../canonical-residues.json` and compare the resulting bytes with `gap-750032.json`. For a separate Python progression verification, pass a JSON array containing that single object to the original `../verify_residues.py`. The exact normalized residue vector has SHA-256 `e942e54a84565a20014dd2904bc2a5bf502171117d8dfd7af511065cdc6e83a6`. The first covering prime at each site, serialized as little-endian unsigned 32-bit integers, has SHA-256 `a5b9a767d0c3ed84e565aaa6b6453d3c2611e7d25e462fcabdad9b6c7eb181f9`.

The old certificate remains an independently reproducible bound used as the starting point for this search. This is a finite numerical lower bound on the canonical function. The asymptotic order in Erdős 687(i) remains open.
