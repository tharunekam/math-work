# Left diagonal periods and cross-scale Newton coefficients

The following calculation bounds the depth reached by a dyadic comparison
of the genuine singleton orbit. It extends the provable range of exact
left-edge cancellation. The parity of the remaining interior terms is open.

## Prior results used

Let x(t,p) be the canonical singleton state. Put D_i(t)=x(t,i-t) and
R_i(t)=x(t,t-i). Jen and Rowland established eventual power-of-two
periods for left diagonals. Rowland proved Wolfram's criterion for a new
record period. A white predecessor allows the next column to integrate
its other input, and an odd block sum doubles its period. Rowland also
observed the following black latch. The original proofs appear in
section5, Proposition2 and its following paragraph.

Eric S. Rowland, *Local Nested Structure in Rule 30*, Complex Systems
16 (2006), 239–258.
https://ericrowland.github.io/papers/Local_nested_structure_in_rule_30.pdf

Tigran Nersissian's Newton support S_(j+1) has indicator A(j,n) for
R_j. First contact determines its least index. The Boolean Pascal
transform relates the coefficients to the diagonal values. Its inverse
is the same transform. His finite-degree bound also gives the right
diagonal estimate used below.

T. Nersissian, *Diagonal Periods and Newton Supports of Rules 30, 86 and
135*, arXiv:2609.25077v1.
https://arxiv.org/abs/2609.25077

T. Nersissian, *Diagonal Bases and Diagonal Periods of Elementary
Cellular Automata*, arXiv:2609.25078v1, Theorems6–8, Remark14 and §12.1.
https://arxiv.org/html/2609.25078v1

The finite geometric Rule150 kernel argument and arbitrary-period
multipliers used here are from W09's 08b0a4c08c609e90d7d2331140a507ea4e5a695f
checkpoint, DYADIC-SOURCE-PROOFS.md. The following spacing and
coefficient applications are given by direct argument. External
novelty has not been established.

## Seven depths between higher record doublings

The left-aligned recurrence is

    D_i(t+1) = D_(i-2)(t) XOR (D_(i-1)(t) OR D_i(t)).

Take one eventual period common to an initial band of depths. The
minimal common period Q_j of depths0 through j is a power of two.
On extending the band, the new period is either Q_(j-1) or twice it.
Indeed, if the predecessor is black at some phase, then once per
period the update loses its dependence on the old D_j and resets it.
If the predecessor is identically white on the tail, the update is
integration of the other periodic input. These are Rowland's two cases.

Suppose j is a record depth and Q_j=2 Q_(j-1)>2. Shrink to a common
time tail for the finitely many columns in use. Write X=D_j. The
preceding D_(j-1) is white throughout that tail, and X has least
period Q_j. The subsequent columns obey the following constraints.

1. D_(j+1) latches to one. Its next value is X OR its current value,
   and X takes value1 in every full period.
2. Write C=D_(j+2). Then C(t+1)=1+X(t) over GF(2). Thus C has the
   same least period Q_j and takes both values.
3. Write Z=D_(j+3). Its update is Z(t+1)=NOT(C(t) OR Z(t)). An
   identically white tail for Z would force C identically black.
4. If D_(j+4) were white on a tail, its two preceding columns would
   agree there, so Z=C. The third relation would force C to alternate.
   This contradicts its least period Q_j>2.
5. If D_(j+5) were white on a tail, it would force D_(j+4)=Z.
   The two updates would then give Z(t+1)=NOT(C OR Z)=C XOR Z.
   The two Boolean expressions agree only for C=Z=1. They would
   therefore force the next value of Z to be0 at every late time,
   contradicting the required constant value1.

None of D_j through D_(j+5) can consequently be white on an entire
tail. A new record doubling needs a white immediate predecessor.
The next record depth is at least j+7.

The local conclusions in items4 and5 have a canonical Lean source in
LeftClockSpacing.lean. It directly defines each diagonal using
Rule30.state and proves implications after an arbitrary common onset.
At the time of writing its hosted Lean check is pending.

## An explicit clock and onset bound

Until the common band period reaches4, its exponent is at most1.
Starting with the record which gives4, each subsequent doubling costs
at least seven depths. If r is the exponent of Q_j, then
7(r-2)<=j whenever r>=2. Therefore for every j>=0,

    Q_j <= 4 * 2^floor(j/7).

Let T_j be a time from which all depths through j have common period
Q_j. Take T_0=0. Assume the preceding band repeats from T_(j-1).
The predecessor is either black at some phase of that first full
period, resetting D_j by T_(j-1)+Q_(j-1), or is always white.
In the latter case D_j integrates a periodic word and is periodic
with period at most twice Q_(j-1) from T_(j-1) itself. The least
eventual period Q_j is a valid period from the stated point in each
case, since the whole resulting infinite tail is already periodic.
Consequently T_j can be chosen to satisfy

    T_j <= SUM_(0<=i<j) Q_i <= 52 * 2^floor(j/7).

For the last inequality write j=7b+a with 0<=a<7. The geometric sum
of 2^floor(i/7) is (7+a)2^b-7, bounded by 13*2^b. This also covers
j=0 with the empty sum.

For k>=6 and j<=7k-36 we have floor(j/7)<=k-6. Thus Q_j divides
H=2^k and the stated common onset T_j is at most H.

## Cross-scale coefficient identities

For u<=r<H and powers H<K, binomial inversion and the seed support
wedge give

    A(H+r,H+u) = XOR_(v submask u) x(H+v,v-r).

Inverting the same formula at K and summing their difference over
u submask r leaves exactly the center difference. Each proper submask
v of r occurs an even number of times and v=r occurs once. This
calculation classifies the earlier dyadic readout as a change of
coordinates for the original center comparison.

A different placement aligns the left boundaries of the two rows.
For d,u>=0 with d+2u<2H and u<H, inversion gives

    A(2H-d,H+u) = XOR_(v submask u) D_(d+2v)(H+v).

Indeed the low submask v contributes R_(2H-d)(v)=0, while the
submask H+v contributes x(H+v,-H+d+v)=D_(d+2v)(H+v).
If every D_i through i=d+2u has settled by H with period dividing H,
then H+v and K+v have the same phase for each v. Hence

    A(2H-d,H+u) = A(2K-d,K+u).

The original clock bounds already imply this for d+2u<=k. The
nonlinear spacing estimate implies it for d+2u<=7k-36 when k>=6.
Here 7k-36<H for every k>=6, so the other conditions follow.

At centers 2H-d and 2K-d with 1<=d<=min(k,H-1), the submask index
H-d has k-popcount(d-1) one bits. It produces exactly
2^(k-popcount(d-1)) terms. Since 2^popcount(d-1)<=d, the number
is at least H/d. The same count applies to all d<H. For d of order k,
the bounded fringe certificate covers at most O(k) small submasks.
These counts describe possible summands. They give no lower bound on
the number of nonzero coefficients or on the parity of the remainder.

## Consequence for W09's genuine 11-source residual

Use H=2^k, 0<=r<H and m divisible by4 with even binary popcount.
W09's geometric proof cancels an individual moving source at depth
j<H whenever its temporal amplitude has already reached, by age H,
a power-of-two period dividing H. In that proof one may simply take
the common phase length equal to H. The same four possible coefficient
prefixes vanish. The proof is independent of the phase word's values.

For k>=6 this applies throughout 0<=j<=7k-37 on the left.
The genuine amplitude there is D_j(t)D_(j+1)(t). On the right the
genuine amplitude is R_j(t)R_(j-1)(t), with the depth-zero source
identically zero. Its period divides H whenever F_(j+2)<=H, using
F_0=0,F_1=1. Indeed the maximal Newton index M_j obeys
M_0=0, M_1=1 and M_j<=1+M_(j-1)+M_(j-2)<=F_(j+2)-1.
All basis indices then lie below H, and Lucas gives period H.
This is the familiar Fibonacci ceiling from Nersissian's support
calculus. Impose j<H on both sides as in the kernel argument.

The additional left depths come from the nonlinear update and the
spacing proof. They improve the excluded strip in W09's actual-seed
residual. To settle the original question one must still prove odd
parity somewhere in the deeper residual at arbitrarily late scales
for every required period multiplier.

The claims_audit agent independently reviewed the seven-depth spacing
argument and the original left-fringe coefficient identity. It also
gave the stronger counting bound H/d recorded above.

