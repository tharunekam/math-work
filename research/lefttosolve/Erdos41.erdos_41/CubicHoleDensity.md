# Positive density of empty runs between consecutive cubes

Fix an integer `h≥1`. For every B₃ set of nonnegative integers `A`, let
`E_h(A)={k≥1 : A∩[k³,(k+h)³)=∅}`. There are constants `c_h>0` and `C_h<∞`, independent of `A`, such that for every positive integer `M`
```
|E_h(A) ∩ [M,C_h M]| ≥ c_h M .
```
Consequently the set of starting indices of empty runs of `h` consecutive cubic intervals has positive lower asymptotic density, uniformly in the choice of B₃ set. This statement concerns the cube-root coordinate. It allows a positive lower bound for the counting function divided by the cube root of its argument.

## A regular comparison sequence

Set `B=h+1`. In each band `I_i=[(Bi)³,(Bi+h)³)`, choose a representative `a_i∈A∩I_i` if one exists, and otherwise set `a_i=(Bi)³`. Call the second kind of index bad. The sequence is strictly increasing. Its values obey
```
(Bi)³ ≤ a_i < (Bi+h)³.
```
In particular, with `G=3(B+h)³`, one has `a_(i+1)-a_i≤G(i+1)²`. This follows from `(x+d)³-x³≤3(x+d)²d` applied to `x=Bi, d=B+h`. For `m≥1`, we also have `2a_(3m)≤a_(6m)` because `a_(3m)≤(4Bm)³` whereas `a_(6m)≥(6Bm)³`.

## Signed tickets and their budget

For a width `m` and `1≤r≤m`, take indices `i∈[m,2m)`, `j∈[2m,3m)`, and `s∈[0,r)`. Let `c` be the first index with `a_c≥a_i+a_j` and set `k=c+s`. Then `j<c≤6m` and `k≤7m`. The signed integer `a_i+a_j-a_k` lies in `[-49G m²r,0]`. Indeed, `a_(c-1)<a_i+a_j`, and every gap from `c-1` through `k-1` is at most `49Gm²`. There are `m²r` tickets in that box.

Choose `L=98G+3`, `b=16^L M`, `m_v=b4^v`, `r_v=16^(L-v)`, for `0≤v<L`. Each box has the same size `X=b²16^L`. The first-coordinate ranges of different boxes are disjoint. The ordered triples of indices attached to distinct tickets are distinct, since within a box the first two coordinates determine the crossing and hence the third determines the offset. On tickets with all three indices good, their signed values are distinct by B₃ uniqueness: equality gives the corresponding unsigned triple equality after exchanging the third coordinates. As both triples have strictly ordered coordinates, their signed coefficient multisets identify the third and the two increasing positive indices. Thus there are at most `98GX+1` good tickets, using even the looser symmetric interval capacity. The total number of tickets touching at least one bad index is at least `LX-(98GX+1)≥2X`.

## Cost of a bad index

In a fixed box, a specified first or second coordinate has at most `mr` completions. To count tickets with specified third coordinate `k`, fix `s` and `i`. Then `c=k-s` is fixed and
```
a_(c-1)-a_i < a_j ≤ a_c-a_i.
```
This display uses integer subtraction. Its length is at most `G c²≤36Gm²`. Successive possible middle values in `[2m,3m)` differ by at least `m²`: the next band begins at `(Bj+h+1)³`, while the old representative is smaller than `(Bj+h)³`, and `j≥m`. Therefore at most `36G+1` middle indices are possible. After summing over the `r` offsets and `m` first coordinates, any one bad index destroys at most `Kmr` tickets of a box, with `K=36G+3` including its two other roles.

Let `D` be the number of bad indices in `[b,7b4^L]`. Dividing the total spoiled-ticket count by `X=m_v²r_v` yields
```
2 ≤ K D Σ_(0≤v<L) 1/m_v ≤ 4KD/(3b).
```
In particular `D≥b/K`. Each such index produces a distinct start `k=Bi` in `E_h(A)`. All these starts lie between `M` and `C_h M` for `C_h=7B·16^L·4^L`, and `b/K≥M/K`. One may take `c_h=1/K`. For `T≥2C_h`, choosing `M=⌊T/C_h⌋` gives `|E_h(A)∩[1,T]|/T≥1/(2KC_h)`.

## Kernel verification

The complete fixed-width finite counting result is kernel checked in Lean 4.33.1. `Erdos41.CubicHoleDensity.scale` proves `M≤K·(starts A h M).length`, with the same explicit constants as above, at commit `0089b142db4d79a09b20363f8cd3bb35157bdbd1`. The enumerator lists exactly the starts in the designated range. `Erdos41.CubicHoleLowerDensity.lower_density` proves the estimate through every cutoff `T≥2C_h` at commit `f2f4caa48b85377dd663b711674b2ae0385ba920`. The per-module receipts include the pinned compiler, source/object hashes, stdout, exit status, and the standard axiom sets. The constants in `UniformLogCubicHoles.md` use a different, widened comparison grid.
