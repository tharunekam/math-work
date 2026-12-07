# Complete 720-stripe cells beyond the 260-factor progression

Each stage of `stripe-720-closed-cells.json` preserves every previous phase and proves proper divisibility throughout an entire previously nonempty two-dimensional residue class. Run `python3 stripe_720_closed.py` beside the initial density and base certificates. Its final test recomputes the exact uncovered fraction on all 48 potentially exceptional cells.

The first stage treats `(k,l) ≡ (4011,0) mod 4320`. The earlier 260-row sieve confined all survivors to a translated lattice; its absolute anchor is `(120651,0)` and its generators are `(129600,0)` and `(64800,12960)`. The surviving set projected onto a 315-by-315 refinement occupies exactly 3,570 of the 99,225 cells. Twenty-one new row phases cover all but eight of these. Two parallel lines modulo 2 finish four remaining cells, and three parallel lines modulo 3 finish the other four. The verifier explicitly checks each of these packets and independently replays the complete prime-power CRT transfer on the original unsplit target.

This first extension gives 286 compatible factors. Their exact joint density on `l=720t` is `6669850578724775341/6669858497702400000`. The initial 260-factor system and its all-primes obstruction remain available separately.
