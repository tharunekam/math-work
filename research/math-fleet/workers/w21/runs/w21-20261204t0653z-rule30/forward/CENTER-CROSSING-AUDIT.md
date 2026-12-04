# When does an eventual left-diagonal color give a center bit?

Write D_j(t)=x(t,j-t). The center samples c(j)=D_j(j), exactly once
on each diagonal. A white tail at depth j and black tail at j+2 imply
c(j)=0 and c(j+2)=1 if both tails have begun by ages j and j+2.
Infinitely many pairs with those *on-time* onsets would exclude a
two-periodic center. The published unbounded supply of eventual pairs
does not include that timing assertion.

There is an actual counterexample to the claim that every such pair
yields different central samples. D_28 becomes permanently white at
age 31; D_30 becomes permanently black at age 33. Yet c(28)=c(30)=1.
At depths 399 and 401 the observed centers are 0 and 1, but both
diagonals only reach their final constant color at age 501. Those
center values cannot be read off from the onsets.

The exact finite recurrence through depth 1024 finds four completed
settled white/black pairs: the white depths are 2, 7, 28 and 399.
Only the first two pairs have begun in time at both center crossings.
This neither bounds the number of later on-time pairs nor proves they
are unbounded. Increasing the cutoff alone would not supply that proof.

The calculation uses D_0=1 and D_1=(0,1,1,...). To append a diagonal,
use z(t+1)=a(t) XOR (b(t) OR z(t)), z(0)=0, with the preceding two
diagonals a,b. After both inputs settle, a whole common period acts
on the one current Boolean z. Three consecutive period-boundary states
give either a fixed point, one transient period then a fixed point, or
a two-cycle. Direct backward comparison computes the minimal onset.
The companion script checks the resulting description against every
generated value. A separate packed-space simulation of the actual full
row through age 1100 confirmed all four reported pairs, the last
contrary color immediately before each nonzero onset, and the four
pairs of center samples.

The left-diagonal recurrence and existence of infinitely many settled
pairs are prior results in the Rule 30 Prize Kit (see LAG-TWO-PROVENANCE).
The program provides a finite timing audit and is not a proof of
nonperiodicity of the center.
