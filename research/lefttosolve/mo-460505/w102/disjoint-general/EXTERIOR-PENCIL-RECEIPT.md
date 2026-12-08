# Exterior pencil multiplicity and moment verification receipt

Mathematical proof commits:
- d5838756f6f24e492f0c99435a184701ed4ebf43: unrestricted E>=min(n+2,2k-1).
- 1bd45cafdff5db7515253181efac543bf2956f5c: residue and optimized integer-lattice moment inequalities.

Executed source commit: 93dfc50bd4e70e999c258c3d6bde92a73675b1f3.
The published blob c399dbb71b35b6a1719172bfcca787af6577108f matches the local executed Python file via git hash-object; the proof texts also match their published read-backs.

Command: python verify_pencil_moments.py
Exit: 0. Exact stdout:

```
Six polynomial identities: PASS; SymPy 1.14.0
demonstration box: 3<=k<=30, k+1<=n<=100, n+1<=t<=2m
positive elementary integral candidates: 1435
successive exclusions: uniform, residue, lattice: 0 1 0
first examples: [None, (10, 35, 36, 91), None]
```

SHA-256 of source: d8177f41abb0f55e7ca5afe7d061275c5f8ff9887e4f2526d73d51aeb7ea1dad
SHA-256 of stdout: eead4e4252daadc40e425c0bf55b9ff450fc44193b197d5d3e0cc722ac0660e5

The sample excluded by the residue bound has k=10, n=35, s=36, m=325, t=36 and E=91. Its residue a=(36-325) mod 9=8 implies E>=1+36*7=253. This is an arithmetic illustration, not an assertion that these parameters satisfy other known geometry constraints. The finite audit is not an exhaustive search for witnesses; it checks only the elementary integral counts in the source. All stated general bounds follow analytically outside the demonstration box. No Lean kernel checker was available in this local execution and no root solution is claimed.

Central registry read-back in this session: matching w102-geometry-continuation, generation 17, expires 2026-12-08T06:42:52.650508Z; guarded renewal run 47998353907 still queued. Legacy registry on math-fleet-control was read (blob 4646d2c48bd2b5151452c9f455488d76f9c89022); its MO 460505 lease and publication intent are null. Census 47505631486 completed successfully; constructive continuation 48030077918 remains queued at admit. No competing renewal, reservation, or constructive job was submitted. Public problem page still open.
