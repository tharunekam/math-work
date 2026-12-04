# Finite eastern history and edge clocks allow arbitrary later center words

Let $x_t$ be the actual Rule 30 singleton row at age $t$. Choose natural
numbers $D,H,L,A$ with $A>D+H+L$. Restart at age $A$. For any prescribed
$L$ bits there is a finite row $y$ with the following properties under
ordinary Rule 30 evolution.

* At the restart, $y$ agrees with $x_A$ outside
  $[-H-L,-H-1]$.
* For each $0 ≤ h ≤ H$, the complete eastern half, including the
  center, agrees with that of $x_{A+h}$. The center at the next $L$
  ages, $A+H+1$ through $A+H+L$, has the prescribed bits.
* For every $s ≥ 0$, both orbits agree at every left-edge site
  $-A-s+j$ with $0 ≤ j ≤ D$, and every right-edge site
  $A+s-j$ with $0 ≤ j ≤ A+H$. These moving diagonals retain
  their complete future phase words and settling behavior measured
  from the restart.

**Proof.** At time $n$, the center depends only on initial sites
$[-n,n]$. Its dependence on the single site $-n$ is a Boolean
bijection once $[-n+1,n]$ is fixed. A change at $-n$ travels along
the unique path of $n$ eastward steps. The rule is permutive in its
left input at every step, and sites ahead of the change still agree.
This is the standard left-permutive propagation used in
`MathFleetW21Rule30.evolve_boundary_diff`.

For $k=1,…,L$ choose the bit at $-H-k$ to give the prescribed
center at time $H+k$ after the restart. Previously set center symbols
depend only on initial sites strictly to its east. All other initial
bits may therefore be kept equal to $x_A$.

At time $h ≤ H$, the backward cone of each eastern site begins
at an initial position at least $-h ≥ -H$, where the two rows agree.
At time $s$, the backward cone of the left-edge site $-A-s+j$ ends
at $-A+j ≤ -A+D < -H-L$. The cone of the right-edge site $A+s-j$
begins at $A-j ≥ -H$. Each of these cones misses the modified block.
The original edge cells are unchanged and remain the extremal black
cells under the update.

When $H+1 ≥ p$, the prescription can repeat the last $p$ observed
center bits for any chosen finite number of additional steps. Thus
finite eastern history and any fixed finite collection of exact
leading clocks permit arbitrarily long periodic continuations as
the restart age grows. The row $y$ is supplied at the restart.
Whenever its prescribed center word differs from the actual one, it
cannot have the singleton as its ancestor $A$ ticks earlier.
The construction places no infinite periodic tail in the singleton orbit.

**Sharp ancestry threshold when the whole east is known.** At a nominal
age $U$, suppose a row has the same cells as $x_U$ at all sites $i≥0$
and arises in $h$ steps from a row supported in $[-(U-h),U-h]$, where
$0≤h≤U$. When $2h≥U$, that predecessor and $x_{U-h}$ are both
supported in $[-h,h]$. Equality of their eastern halves after $h$
ticks determines the two predecessors uniquely, hence fixes the entire
row at age $U$. No premise about the colors at either endpoint occurs
in the sponsor's uniqueness theorem.

When $2h<U$, flip the single bit of $x_{U-h}$ at $-h-1$. The site
is inside the permitted support. After $h$ ticks, every site $i≥0$
still agrees in the two rows because its backward cone starts at
$i-h≥-h$. On the next tick the opposite bits at $-h-1$ give opposite
center bits by left permutivity. Therefore $\lceil U/2\rceil$ is
the smallest lookback that determines even this next bit under the
stated support and observation assumptions. The lower-bound example
permits an extremal cell to change when $U-h=h+1$.

This corollary uses the sponsor lemmas *whole_right_determines* and
*first_exterior_discrepancy* in
lean/Ruliology/CellularAutomata/Rule30HalfAgeOrigin.lean,
WolframInstitute/Rule30PrizeKit commit
9cf48d591785a51168f591c763de379ae7bb22b6, Git blob
7f2b4a9fb5c6a010f9663fb73c918e64c2d4ab25.
