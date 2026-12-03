# Free eastern-mask language and a stronger spatial complexity criterion

Exact target: Rule30.centerColumn_not_eventually_periodic, single black seed.
This is ordinary mathematical research, not a root proof or a Lean verdict.

## 1. A finite deterministic counting automaton

For an arbitrary fixed binary center driver c[0..m-1], let a[h]=x(s+h,1)
and b[h]=x(s+h,2), so a[h+1]=c[h] xor (a[h] or b[h]).
Write e[h]=(1-c[h])*a[h] for the masked east readout. Relax b to an
arbitrary binary input word and a[0] to either bit. Every actual mask
for this center driver belongs to the resulting finite language.

After any mask prefix the possible a states form one of U={0,1},
A={0}, B={1}. Start in U. For a white center tick (c=0), the labeled
transitions are U --0--> U, U --1--> B, A --0--> U, B --1--> B.
For a black tick (c=1), they are U --0--> U, A --0--> U, B --0--> A.
These transitions follow immediately from the displayed local update,
by allowing b[h] to be either bit. They are deterministic in the
emitted mask symbol. Distinct prefixes remain distinct under any
extension. Thus if (u,a,b) counts prefixes whose possible-state sets
are U,A,B, respectively, the exact counting updates are
white: (u+a,0,u+b); black: (u+a,b,0). The number of free masks is
u+a+b. This is exact for arbitrary independent b inputs, only an upper
bound for the actual right half, which has its own dynamics.

In particular, inside a white run the mask must be nondecreasing.
A white run of length L>=1 followed by one black tick has row counts
from U,A to U,A respectively [[1,L],[1,L-1]]. With >=2 black ticks,
both terminal states merge to U, yielding L+1 and L possible masks
from U and A respectively. This takes account of constraints across
adjacent white runs, unlike the earlier independent-white-tick bound.

## 2. Uniform exponential bound with exact rational constants

Let r=677/500 and w=37/50. Give U potential 1, A potential w.
For a completed white run of length L followed by one black tick,
the total potentials generated from each state are 1+Lw and
1+(L-1)w. They satisfy
  1+Lw <= r^(L+1),
  1+(L-1)w <= w*r^(L+1).
If the run is followed by at least two black ticks, the corresponding
totals are L+1 and L, satisfying
  L+1 <= r^(L+2),
  L <= w*r^(L+2).
All four inequalities hold for L=1,2,3 by integer cross multiplication
(the exact base tests are in mask_language.js). For L>=3 the ratio of
each left side at L+1 to that at L is at most 4/3<r, proving all L by
induction. Any additional black ticks only increase the right side.
Leading black ticks preserve U. After the completed blocks there can
be a trailing white run of length L>=0. From U there are L+1 possible
masks; from A there are max(1,L). The inequalities
  L+1 <= 2*r^L,
  max(1,L) <= 2*w*r^L
hold for L=0,1,2,3 by the same exact check and for L>=3 by the same
ratio argument. In particular a zero-length tail is covered.
Multiplying these potential inequalities through the consecutive
blocks proves that for every m and every fixed center driver of
length m the free mask count is at most 2*(677/500)^m.

## 3. Consequence for actual seed and every possible period

Use the previous w09 masked triangular bijection: for fixed mask
e[0..m-1], the western word W_m(s)=(x(s,0),...,x(s,-m)) uniquely
determines, and is uniquely determined by, the center word
C_m(s)=(c(s),...,c(s+m)). In particular, for fixed C_m and e, there
is at most one possible actual W_m. Therefore for every finite
family of starts, each fixed C_m has at most 2*r^m distinct W_m
and the number of distinct C_m is at least the number of distinct
W_m divided by 2*r^m. A sharper bound uses the actual free language
count of the first m bits of each C_m in place of the uniform bound.

Let D(m)=# { W_m(s) : s>=0 } over all actual ages. If the center is
eventually periodic with onset T and positive period P, the ages
s>=T have at most P distinct C_m. The earlier ages contribute at
most T distinct W_m. Hence for all m,
  D(m) <= T + 2*P*(677/500)^m.
Consequently unbounded D(m)/(677/500)^m, or in particular
limsup D(m)^(1/m)>677/500, would establish the complete original
all-period, all-onset theorem. This lowers the required exponential
growth threshold from the naive 2 per tick to 1.354 per tick; no
actual-seed lower bound of this strength is established here.

## 4. Exact finite tests and limitations

The accompanying script checks all 511 center drivers of lengths
0..8 by explicit enumeration of initial a and every b word against
the deterministic language count. It exhaustively computes the
maximum language cardinality for each length 0..20, and verifies
the rational base inequalities and the universal bound at those
lengths. On actual seed rows from ages 0..65540 it independently
checks two integer row orientations, plus a scalar update through
age 127. For m=1..27 it measures west-word and center-word diversity
and verifies the conditional bijection on actual observed fibers,
the free language bound for each fiber, and the uniform lower bound
on center diversity. These are finite arithmetic checks, not
independent mathematical review or Lean.

The remaining obstacle is still an unbounded spatial complexity
lower bound, or another full-period argument. The free boundary is
a relaxation and finite observations cannot certify asymptotic
growth. No new exact root solution, official checker run, PR or
prize acceptance is claimed. No public lead token was used or
renewed: the public API could not be refreshed in this environment.
No independent subagent or pinned Lean compiler was available.

## Attribution

The mask identity and left-neighbor recovery are from the sponsor
Rule30MaskedJen module; the forced-west triangular bijection and
previous conditional counting criterion are from the preceding w09
checkpoint. Credit also the sponsor Rule30DrivenLeft and
Rule30Realization modules. The new contribution here is the explicit
free eastern-mask automaton, exact rational uniform upper bound
and resulting stronger conditional spatial-growth criterion, not a
claim of literature-wide priority or the prize solution.

Sources:
https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30MaskedJen.lean
https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/equivalents/CATALOG.md
https://github.com/tharunekam/math-work/blob/2b0a971f1da4f7ca9760aa3bb60f07c7c6735ad7/research/math-fleet/workers/w09/runs/20261203T1722Z-rule30-masked/MASKED-WITNESSES.md
