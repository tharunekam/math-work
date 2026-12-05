# Controlled four-column upper bounds for Rule 30

Let C₄ be the infimum, over all Rule 30 initial rows and fixed strips of four adjacent columns, of the lower asymptotic white fraction. The [previous strip bounds](https://github.com/lhallee/rule30-open/blob/main/Rule30Open/Foundations/StripWhiteDensity.md) gave C₄ in [11/28,2/5], with the universal lower endpoint computational at the time. The file `four-column/FourStrip.lean` now proves the lower bound in pinned Lean, with the finite estimate 11N≤7W₄(N)+15.

The construction below gives an upper bound for the **upper** asymptotic fraction of a genuine whole-line orbit, for every specified initial nonnegative half-line. For the 22-cell strategy, 33W₄(N)≤52N+225 simultaneously for all N. Thus 11/28≤C₄≤13/33, a gap of 1/924. The prescribed half-line may coincide with the nonnegative half of the prize seed; the constructed negative half may differ, and Problem 2 remains open.

## Finite game and potential

Choose a window of K consecutive bits, indexed from the low bit on the left. Let S(s,l,r) be their next row under Rule 30 from state s with exterior bits l,r. Let w(s) count the whites among the four low bits. Given integers q,p, search for a nonnegative integer potential P satisfying

    for every state s and every right bit r, there exists a left bit l
    with P(S(s,l,r)) + q·w(s) ≤ P(s) + p.

Starting with P=0, replace each entry by the maximum of its previous value and

    q·w(s)−p + max over r of (min over l of P(S(s,l,r))).

Each recorded table stabilized after finitely many integer updates. Its validity only requires checking the displayed inequality. The independent replay in `control/controlled_upper.mjs` reconstructs every successor cellwise and checks each state and both right inputs. The 22-cell table has 4,194,304 states and 8,388,608 such checks. The normalized table digest and iterations are in `receipts/ControlledUpper.cellwise.json`.

| Target columns | K | q | p | max P | Asymptotic white fraction |
|---|---:|---:|---:|---:|---:|
| Two | 8 | 5 | 3 | 16 | 3/10 |
| Four | 10 | 12 | 19 | 79 | 19/48 |
| Four | 16 | 19 | 30 | 129 | 15/38 |
| Four | 20 | 26 | 41 | 177 | 41/104 |
| Four | 22 | 33 | 52 | 225 | 13/33 |

## Realizing the control in an honest lattice orbit

Fix any initial values x(0,j) for j≥0. At each step the current nonnegative half-line gives the full observed window s and the true right exterior r already. Choose l minimizing the successor potential, choosing false at ties, and update all nonnegative indices using this l at the left boundary. This defines every nonnegative half-line row inductively. Summing the checked inequalities gives

    q·W(N)+P(s_N)≤pN+P(s_0).

The nonnegative half-line extends to a full spacetime configuration. If adjacent columns b(t),c(t) are already given, recover their left neighbor by a(t)=b(t+1) XOR (b(t) OR c(t)). Iterating this formula constructs all negative columns. The rule at column zero agrees with the chosen boundary input, and cancellation of XOR proves it at every reconstructed site. Alternatively, one can reconstruct beginning with columns 0 and 1, in which case the rule at 0 follows directly from the cancellation formula. The initial row of this whole-line orbit still agrees with the originally prescribed right half.

The small ten-cell controller was encoded directly in Lean as 32 groups of finite cases, together with the telescoping inequality, the controlled half-line and the full-orbit construction. The separate large-table results are reproducible integer certificates. A checked table at each of finitely many window widths does not by itself imply C₄=11/28.

The Lean upper witness uses `control/HalfLineControl.lean` and `control/FourUpper.lean`. Source and compilation receipts are maintained separately so exact checked artifacts can be distinguished from finite computations.
