# Uniform actual-palette obstruction for bounded multiplicity of rational height residues

Research-only. This strengthens RATIONAL_HEIGHT.md by removing all large-denominator assumptions. The result applies to rational folded column configurations with arbitrary prime-power denominators, including correlated CRT sign patterns, not only the preceding high-denominator example.

## Hypotheses
Normalize common vertical row spacing to 1. Fix any pin whose squared horizontal gaps to opposite columns are integers; e.g. both colors are in integer horizontal columns. Let the opposite color have N points in m distinct columns. In each column the vertical offsets from the pin are a_j/q_j + k, gcd(a_j,q_j)=1, q_j>=1, k integers in some interval of diameter <=R. At least b>=1 points in each selected column (different columns may have different occupancies and intervals). Assume each fractional height class modulo 1 occurs in at most M columns. Subtracting the pin height preserves this multiplicity. Rationality of the offsets is essential.

## Partition by ACTUAL distance invariants
For each j partition by g=(q_j,a_j² mod q_j). Every squared distance from this column has reduced denominator q_j² and, after multiplication by q_j², numerator residue a_j² mod q_j. Thus different groups have disjoint actual pinned palettes. This is an exact equality obstruction, not counting a residue envelope.

Let rho(q) count roots t²=1 mod q. For odd p^e the only roots are +/-1, since p cannot divide both t-1 and t+1. For 2^e the counts are 1 (e=1), 2 (e=2), and 4 (e>=3): precisely one of t-1,t+1 is divisible by 4, the other has valuation 1, so t=+/-1 mod 2^(e-1); all four lifts work. CRT multiplies counts. q=1 has one residue. With q*=q/gcd(q,2), each odd prime power >=5 has root-count/sqrt(p^e)<=1, prime 3 contributes <=2/sqrt(3), and the 2-adic factor (normalized by sqrt(2^(e-1))) contributes <=2. Consequently
  rho(q) <= (4/sqrt(3))*sqrt(q*) < 3 sqrt(q*).
For a unit residue a, b²=a² mod q has exactly rho(q) roots b by dividing by a. The same count is 1 when q=1. In group g every such numerator residue corresponds to exactly one possible fractional height class. Hence its number of columns s_g satisfies
  s_g <= M rho(q) <= 3 M sqrt(q*).

## Sum the actual energies
Write N_g for the point count of group g, so N_g>=b s_g. Each column palette has between half its occupancy and its occupancy many actual distances (exactly its occupancy if q>2). For two distinct columns with unequal horizontal squared gaps, their intersection is <=1+2R/sqrt(q*) by RATIONAL_HEIGHT.md; the case q=1 follows directly by fixing k-l in a range of diameter 2R, since product of difference and sum is a fixed nonzero value. For equal horizontal squares, the columns are a symmetric pair about the pin, and these pairs are disjoint. Their ordered intersection contribution is at most N_g. Thus, if m_v is multiplicity of each actual distance in the group, then
  sum m_v >= N_g/2,
  sum m_v² <= 2N_g+s_g(s_g-1)(1+2R/sqrt(q*)).
Cauchy-Schwarz gives the actual group union size at least
  N_g/[4(2+(s_g-1)/b*(1+2R/sqrt(q*)))].
Since s_g<=m and s_g/sqrt(q*)<=3M, the group denominator is <=4(2+m/b+6MR/b). The groups have disjoint actual palettes, so their sizes add:
  K >= N / [4(2 + m/b + 6 M R/b)].
This is a lower bound on the actual cross-distance count, not a condition on a modular alphabet or an upper-envelope count. No absolute coordinate-height restriction, bound on the denominator, or assumed distribution of primes is needed.

## Consequence for a balanced full folded checkerboard
If there are m columns with r even rows each, each color has r/2 points in every column (arbitrary phase per column), n=mr/2, b=r/2, R=r-1. Therefore
  K >= n / [4(2+2m/r+12M)].
In particular, if m/r is bounded and the rational offsets are pairwise distinct modulo 1 (M=1), the ACTUAL palette is uniformly linear regardless of denominators. The same is true for bounded multiplicity M. If M=O(sqrt(log n)), the classical order n/sqrt(log n) remains a lower bound.

Stronger concentration conclusion: suppose m/r is bounded and a hypothetical family has K=o(n/sqrt(log n)). For each fixed L>0, select only opposite columns whose original fractional-height class occurs in <=L sqrt(log n) columns. They still have b=r/2, R=r-1, selected m'<=m, and selected multiplicity M<=L sqrt(log n). Applying the theorem to this subset shows its point count must be o(n); equivalently the fraction of columns in such classes tends to zero. This holds uniformly at every pin of a full checkerboard. Thus almost all columns of a successful rational-fold family must lie in repeated residue classes of multiplicity exceeding every fixed multiple of sqrt(log n). Merely mixing many CRT signs or increasing denominator complexity without repeating residue classes cannot work.

This does not exclude rational folds with heavy residue-class repetition, extremely wide aspect ratios, noninteger horizontal squared gaps, or arbitrary non-column planar masks. It does not solve the exact root.
