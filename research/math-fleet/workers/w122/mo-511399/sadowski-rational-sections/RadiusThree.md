# Positive integral inputs on the radius-three shell

On Sadowski’s Pell family, all 436 sections whose largest absolute generator coefficient equals three have no positive integral input at any positive integral Pell parameter. The signs of the three coefficients are identified simultaneously because negation of a point preserves its first coordinate. The enumeration includes the four rational two-torsion translates of every representative. Together with the radius-two computation, this accounts for 687 sections.

For a fixed section, use the exact polynomial division and conjugate-norm argument in `exceptional.py` to bound the parameter beyond which its coordinate cannot be an integer. Across these 436 sections, the two positive Pell orbits have 2,321 earlier parameter values to check, counted with multiplicity across sections. Evaluating all of them exactly gives no positive input. The largest individual stopping bound is 114237596140039231788.

Run `exceptional_shell.py 2 3 PART 4 new-shell-3-PART.jsonl` once for each PART in 0 through 3. Run `pack_shell.py 3` to check the coefficient set and compare both SHA-256 digests. The compressed ledger contains a stopping bound and finite evaluation count for every section.
