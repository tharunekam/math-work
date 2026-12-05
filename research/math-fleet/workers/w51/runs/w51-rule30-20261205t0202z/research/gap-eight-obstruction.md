# Gap-eight walls and a twenty-cell Rule 30 strip

Let $A=10011\,0^8$ and $B=11011\,0^8$, with time running from left to right in each word. Both the repeated wall $B$ and the repeated mixed wall $AB$ admit an infinite width-20 strip trajectory whose visible east signal is not ultimately periodic.

The model prescribes the value $c(t)$ at site 0 and permits a freely chosen exterior value $u(t)$ at site 21. Interior sites $1,\ldots,20$ obey $x_j(t+1)=x_{j-1}(t)\mathbin{\mathrm{xor}}(x_j(t)\lor x_{j+1}(t))$. The visible signal is $c(t)\lor x_1(t)$.

## Closed walks

Each row of the table describes **two** walks. They start and end at the same packed 20-bit state, with the same wall phase. Bit zero of the state is site 1. At the indicated tick the wall is white, and the two walks give site-1 values 0 and 1 respectively. Tick 0 is the initial state, before the first exterior input.

| Repeating wall | Initial strip | Walk length $L$ | Witness tick $h$ | Wall phase |
| --- | ---: | ---: | ---: | ---: |
| $B$ | 932949 | 91 | 54 | 2 of 13 |
| $AB$ | 760941 | 130 | 80 | 2 of 26 |

`loops20.json` contains the full four chronological exterior tapes. From this directory, run `python verify_loops.py` to replay all four, using only Python's standard library. The checker updates individual cells and checks the return, wall phase and two observations. `Rule30GapEightLoops.lean` gives the corresponding packed transition and finite statements `W51.GapEight.B_loops` and `W51.GapEight.AB_loops`. Wall and exterior tape integers in Lean carry tick zero in the least significant bit.

For either wall choose any infinite binary sequence $b_0,b_1,\ldots$. Concatenate walk $b_m$ on ticks $mL,\ldots,(m+1)L-1$. The common endpoint and divisibility of $L$ by the wall period give a legal infinite trajectory. Its visible value at $mL+h$ is $b_m$. Choose $b_m=1$ exactly at powers of two. Its infinitely many ones have unbounded intervening zero runs, so it is not ultimately periodic. If the full visible signal were ultimately periodic with period $p$, the subsequence sampled at $mL+h$ would ultimately repeat after $p$ samples. This contradicts the choice of $b_m$.

For each width $1\leq k<20$, restricting either trajectory to the first $k$ cells leaves the same visible outputs. Its value at cell $k+1$ supplies a permitted boundary tape for the narrower strip. Thus these witnesses rule out an argument requiring *all* trajectories of this unconstrained strip model at any width through 20 to have ultimately periodic visible signals under the prescribed wall. An actual Rule 30 half-line constrains the exterior tape through further cells. Whether such an extension exists for one of these concatenations, and what happens at widths above 20, remain open here.

## Separate physical checks

`physical_period.py` tests a different restriction, namely a whole eastern half-line with a common temporal period $Q$ from time zero. With $Q$-bit column profiles, write $(Su)_t=u_{t+1\bmod Q}$. The westward map on consecutive profiles is $(u,v)\mapsto(Su\mathbin{\mathrm{xor}}(u\lor v),u)$. A pair starts an infinite chain of eastern predecessors precisely when it belongs to a directed cycle. This follows by finiteness and determinism. The script checks recurrent pairs with first profile equal to the wall. Its candidate filter uses the necessary condition $v_t=1\Rightarrow v_{t+1}=1-u_t$.

For $B$ repeated at $Q=13$ and $26$, there are zero recurrent starting pairs after enumerating 42 and 1,762 candidate second profiles respectively. The reports are `physical_B13.json` and `physical_B26.json`. For the three-tick walls 001 and 011 and $Q=3,6,\ldots,21$, the enumeration in `triple-profiles.json` yields only two second profiles for each wall, all of time period 3 and on spatial cycles of length 12. The sponsor's `Rule30EtherThree` already exhibits this ether. These computations assume an entire half-line has the specified common period and do not give a general exclusion for a periodic center.

`alternating-ring84.json` records a separate physical example with spatial period dividing 84 and temporal period 6. Its center profile is 101010. Its right neighbor on the three white ticks is 100. This produces a period-three white-tick signal with uniform gap three in the alternating-wall model. It is a doubly periodic configuration with noncompact support.

### A finite western lifetime for the six-tick profile

Run `python verify_ring.py` to check the six cellular updates, the exact periods 84 and 6, the masked profile 111010, and a maximum distance of six between consecutive black sites in every ring row.

Consider any initial row white at every depth $d>w$ west of the observed center. Fix one of the six time phases of this ring. Let $d$ be the first black reference depth strictly beyond $w$ in that phase, so $d\le w+6$. The following two finite observations cannot both agree with the ring:

- the center from time 0 through time $d$, inclusive;
- the masked signal from time 0 through time $d-1$, inclusive.

Indeed, the first western column at time $s$ is the center at time $s+1$ XOR the mask at time $s$. For a deeper western column, the local rule recovers its current bit from the next and current bits at the column immediately to its east, together with the current bit a further cell east. Induction therefore reconstructs the initial west bit at depth $d$ from exactly the two windows above. Their agreement would force both rows to be black at that depth, contradicting the assumed extent of the initial row.

The endpoint is attained for a general initial row. At time zero take the ring row unchanged on and right of $-w$ and truncate all sites further west to white. The two rows first differ from the right at $-d$. The update is permutive in its left argument, so that rightmost discrepancy moves one site to the right per tick. The centers first differ at time $d$, and their masked traces agree through time $d-1$. The same observation windows can be realized by a finite row if the east tail is also truncated beyond the light cones of those observations. In the displayed time-zero phase, choosing $w=71$ gives $d=77$. This attains the uniform excess of six. At age $N$ of the single-seed diagram the west vacuum extends to every depth beyond $N$, so the same finite exclusion applies with $w=N$, without asserting sharpness for that diagram. A periodic center with another masked trace remains possible under this calculation.
