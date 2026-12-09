# Physical black witnesses beyond the rank-37 screen

**Circumference 8 is the sole first-wrap agreement at positive circumferences through 103,079,215,103.** The rank-37 periodic screen leaves the half-sizes 30,643,585,028; 32,212,254,724; and 34,359,738,368 between 4 and the next candidate 51,539,607,552. Direct positive-time computation finds a black cell on each deciding ray.

| Half-size $m$ | First failed index $j$ | Physical right-front site $2j+1$ at time $m+j$ |
|---:|---:|---:|
| 30,643,585,028 | 47 | 95 |
| 32,212,254,724 | 43 | 87 |
| 34,359,738,368 | 43 | 87 |

The new calculation evolves 160 physical right-front columns through $2^{35}=34,359,738,368$ ticks. It then checks each of 80 odd-column tests where needed. Each eight-tick, eight-column transfer is computed from the scalar Rule 30 recurrence. Only 548 ternary input words occur as outputs of a six-column strip over eight ticks, even when all its western words and starting states are allowed. The code generates these 548 words, checks that every eight-column transfer remains in the resulting alphabet and evolves an independently verified periodic 64-column western prefix. A separate checker reads the immutable hexadecimal states and recomputes each reported black cell one site at a time. At every shared observation it also compares all 88 overlapping physical columns with the rank-37 forward program.

## A density refinement from individual black cells

The same observations and the published right-front period records give an upper density of **$49/2^{49}$** for all positive circumference agreements.

At positive half-sizes 32,212,254,724; 34,359,738,368; 51,539,607,556; 65,487,765,508; and 100,931,731,460, site 87 is black at time $m+43$. Its period divides $2^{38}$ because the first changed site after $2^{38}$ ticks is 90. Each of these five different residues modulo $2^{38}$ can be removed from the thirty lifts of the fifteen rank-37 phases. Thus at most 25 candidate half-size residues remain modulo $2^{38}$. The rank-36 window lemma applied to these 25 residues gives at most 49 agreeing circumferences in any trillion consecutive positive circumferences.

The odd records at ranks 39 and 40 select precisely one of the two lifts at their own gate. If the 25 upper-bound phases are extended using only these two gates, each one has exactly two admissible lifts modulo $2^{41}$. Among these at most fifty classes the residue $m_0=30,643,585,028$ is present. Its entire odd-ray prefix through site 93 is white, so in particular it passes both the site-91 and site-93 gates. Its next odd site 95 is black. The published first changed site at rank 41 is 100, so this new black cell removes the entire $m_0$ residue class modulo $2^{41}$. There remain at most 49 eligible half-size classes at that rank. The seven later odd records at ranks 42, 46, 49, 53, 55, 56 and 57 each halve the proportion. Passing from half-sizes to all circumferences divides by two once more. Hence the upper density is $49/2^{41+7+1}$.

The records at ranks 38 through 40 appear in [Rowland's original table, p. 4](https://ericrowland.github.io/papers/Local_nested_structure_in_rule_30.pdf). The record at 41 and the later values are in [OEIS A094604 with source credits](https://oeis.org/A094604/internal). These two numerical inputs have separate provenance from the present first-wrap computations.

```sh
node positive-wide160.js 35 > reproduced-wide.json
node check-positive-witnesses.js geometry-r37.json rank37-forward.json wide160-r35.json
```

The 160-column run finished at [ce8be72d](https://github.com/tharunekam/math-work/commit/ce8be72ddbaabdd7550138795b9b0737b0ddcd1a), file blob `0d277a2fd542dd2e27a220e5f7c92ce69d112171`, source blob `35cf6686d4ab8bdc3475c580faa5ec5ed907a3a9`. The separate 100-column, four-tick direct-cone program is running for independent verification of site 95. The older dual rank-37 proof and the new positive-time computation remain distinct. The future status of the candidate at circumference 103,079,215,104 and the registered half-frequency statement are open at this checkpoint.
