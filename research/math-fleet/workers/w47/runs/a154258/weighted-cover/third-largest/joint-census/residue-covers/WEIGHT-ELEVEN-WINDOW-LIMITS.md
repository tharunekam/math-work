# Limits of the 214 by 108 witness rectangle

For nine specific weight-eleven conductor/parity sectors, explicit assignments in the finite wildcard relaxation cover all but at most the allowed number of arbitrary exceptions. Their actual residues are stored in `weight11-window-limits.json` in precisely the certified column order. `python verify-weight11-window-limits.py` reconstructs every prime-group column, independently counts the uncovered integer shifts, and compares that count with the quota. These assignments establish the limit of this particular finite relaxation and guide the larger-grid search. They make no claim that any true collection of prime residues covers the complete Fibonacci shifts.

| Input parity | Maximal conductor | Uncovered shifts | Allowed exceptions |
|---|---:|---:|---:|
| Even | 19440 | 1081 | 1135 |
| Even | 29160 | 1327 | 1710 |
| Even | 43740 | 1921 | 2556 |
| Even | 52488 | 2862 | 3047 |
| Even | 65610 | 3674 | 3787 |
| Even | 78732 | 4054 | 4501 |
| Odd | 29160 | 1432 | 1717 |
| Odd | 43740 | 2100 | 2563 |
| Odd | 78732 | 4389 | 4506 |
