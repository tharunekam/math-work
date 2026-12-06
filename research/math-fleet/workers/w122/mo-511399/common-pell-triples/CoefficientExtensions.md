# Positive integral inputs from coefficient deformations

The 221,448 primitive models in the common-square census gained 2,516 further marks from $x=(c-a-b)/(ab)$. Repeating integral chords, tangents and all three rational points of order two stabilized after one expansion. The resulting distribution was 218,822 curves with two recorded inputs, 2,621 with three, and five with four. For 1,328,688 of 1,344,484 subsequent signed chords, all three shifted monic abscissas had rational square roots. Testing all 5,314,752 induced half-coordinates and 31,953,194 translates by recorded points gave no additional marks. [Group and half-coordinate calculation](common-group-extension.mjs)

For each of the eleven five-input models, choose any two recorded inputs $u<v$. For each original coefficient $a$, write $1+ua=dP^2$ and $1+va=eQ^2$ with squarefree $d,e$. Replacing all three coefficients independently by matching square classes preserves both input products. The search starts with the original coefficient and every matching seed through 20,000. In split fields it also enumerates all seed solutions by differences of squares. In nonsplit fields with a Pell unit $A+L\sqrt{uvde}$ of at most 256 numerator bits, it adds all reduced seeds whenever $\lfloor\sqrt{(A+1)(v-u)/(2vd)}\rfloor\le200000$. From each seed it takes five steps in either direction and retains positive coefficients below $10^{160}$. The step sends $(P,Q)$ to $(AP+ueLQ,vdLP+AQ)$. [Transport and descent identities](../CommonInputPell.lean)

The 110 source pairs gave 150,592 presentations and 150,489 primitive models. The bounded search through 20,000 used 3,011,554,039 noncontrol tests. Group computations added 631 regular inputs. The resulting count was 149,817 models with two recorded inputs, 657 with three, four with four, and the eleven originals with five. [Deformation verifier](five-source-deformations.mjs)

The small coefficient box $1\le a<b<c\le8192$ and all $1\le u<v\le12$ contained 3,892 matching presentations on 3,449 primitive curves. Searching all primitive inputs through 5,000 recovered three original five-input curves. The second box required $37\le a\le512$, $c\le100000$, and primitive minimum coefficient at least 37. It uses every pair among $16,18,19,22,23,25,26,27,28,30,31,32$, outside the earlier 31-height census. All 73 matching curves had only the two controls through 5,000. The two boxes together gave 3,519 distinct primitive curves. [Coefficient-pair sieve](bounded-coefficient-pairs.mjs)

Four further curves have complete unrestricted positive-input lists. The simultaneous Pell verifier checks every surviving class.

| Coefficients | All positive inputs | Surviving classes |
| --- | --- | --- |
| 1, 110, 5227531 | 4, 360, 528, 47522 | 4 |
| 1, 27, 456274 | 26, 440, 960, 16898 | 16 |
| 1, 15, 1162 | 2, 24, 846, 1520 | 4 |
| 1, 8, 837217 | 1, 17955, 104651, 609960 | 4 |

[Complete unrestricted point data](further-four-complete.json) [Replay the four curves](complete-further-four.mjs)
