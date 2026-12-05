# Least positive separation for each parity of the input

An admissible shift is \(F_s+F_t^2\), with \(s,t\ge2\) and at least one odd Fibonacci value. An odd prime shared by representations of \(n\) and \(n+d\) has been added to a smaller shift with parity opposite to \(n\). Conversely, given two oriented shifts at distance \(d\), adding the prime 3 to both realizes that distance at the corresponding starting parity.

The least positive distance at which this is impossible is 46 when the starting input is even and 48 when it is odd. For every smaller distance finite witnesses use only indices from 2 through 10. These separate thresholds complement the unrestricted least distance 98.

## Preservation of parity for non-Fibonacci distances

Suppose \(0<d\le H<F_{K-3}\), \(K\ge6\), and \(d\) is not a Fibonacci number. Write an oriented shift difference \(F_s+F_t^2+d=F_b+F_u^2\).

When the square indices differ and the larger exceeds \(K\), the proved near-collision theorem says that the shifts either coincide or have a single Fibonacci value as their positive difference. Both alternatives contradict the assumptions.

When both squares have indices at most \(K\) and \(s\ne b\), both linear indices are at most \(2K\). Otherwise the Fibonacci recurrence and monotonicity show that the linear gap is at least \(F_{2K-1}=F_K^2+F_{K-1}^2>F_K^2+H\). When the linear indices coincide, replace the common index by 2 for an odd Fibonacci value or 3 for an even one. The distance and both parity bits are preserved. When the square indices coincide, first make the same replacement for that common index, then apply the bounded-square argument. The reduction preserves the ordered pair of Fibonacci parities at both endpoints, together with the sign and size of the difference.

Both 46 and 48 lie strictly between \(F_9=34\) and \(F_{10}=55\). Take \(K=13,H=48\). Among the 26-by-13 rectangle's 127 distinct admissible even shifts, there are 108 residues modulo 1023, disjoint from their translate by 48. The 124 distinct admissible odd shifts occupy 104 residues modulo 1131, disjoint from their translate by 46. All 92 required smaller-distance witnesses, split as 47 and 45, are explicit in ParityGapData.lean. Both sets of witnesses use indices at most 10.

The finite arithmetic was independently evaluated with exact integers. The three Lean candidate modules are staged for pinned replay; acceptance receipts are tracked separately.
