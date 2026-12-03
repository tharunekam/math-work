# Two-direction and single-star optimization in cubes

For a spanning C₄-free subgraph of Qₙ, let D be the number of empty squares minus the number with exactly two opposite edges. A move improves a graph if it increases the edge count or preserves the edge count and decreases D.

**In Q₅, a finite solver check rules out D > 0 for any graph that resists all single-star moves.** Pair optimality is unnecessary in this dimension. For Q₆ and Q₇, the computations below exclude several targeted families. The existence of a positive-defect graph resisting both kinds of moves in either dimension remains unresolved.

## The finite Q₅ check

Write S for the set of selected directions at a vertex v. A proposed replacement T is feasible exactly when there is no pair of directions i,j in T for which the other two edges of that square are both present. With the star deleted, write bᵢ for the degree of its ith neighbor. For replacements of equal cardinality, the change in D equals the change in the sum of bᵢ over retained directions. This follows by counting adjacent edge pairs, or by expanding degrees in the identity

`D = sum over vertices of binom(deg(v),2) − (n−1) · edge_count + n(n−1)2ⁿ/8`.

The solver represents edges by Booleans. For every vertex and every feasible T, it requires `|S| ≥ |T|`. If the sizes agree, it requires `sum(S) ≤ sum(T)` using the neighbor costs above. Independent conditions prohibit all four edges of a square and enforce strictly more empty than opposite-only squares.

If D is positive, there is an empty square. Translate and permute coordinates to put it at the origin in directions 0 and 1. At any corner of the empty square, selecting just these two directions is feasible, so star optimality requires at least two of the three outgoing edges at that corner. The four possible masks per corner give 256 combinations. The eight symmetries of the square and the six permutations of the other coordinates group these into 16 orbits.

Z3 4.13.3 returned `unsat` for 15 of the 16 orbit representatives directly. The remaining orbit retains all 12 outgoing edges. Choose the outside direction whose translated square has the fewest edges and designate that direction 2. The translated square is C₄-free, with 15 possible edge subsets. Its dihedral symmetries divide those subsets into five classes. Z3 returned `unsat` for every class. The direct unsplit query timed out; the split checks cover it completely. This is a computational result from the displayed constraints. It does not include a separately replayed proof object or a Lean formalization.

The scripts use Python and the system copy of `libz3.so.4`. Reproduce the case split and encoder checks by running these commands in this directory.

```sh
python3 check_n5_orbits.py 0 15 120
python3 finish_n5.py 0 5 120
python3 validate_encoding.py
```

The first command checks orbit indices 0 through 14. The second covers orbit 15. On 48 completely specified graphs of dimensions 4 through 6, the same star constraints agreed with direct independent-set enumeration on every graph. The original results are in `n5orbits*.log`, `n5final*.log` and `validation.log`.

## Tests around the known examples

- The Q₇ witness for the pair-only conjecture fails a star check at 18 vertices. Its two Q₆ layers come from independently positioned copies of the same Q₆ graph. Over all 46,080 relative cube symmetries and all cardinality-maximizing, neighbor-cost-minimizing choices of the vertical edges, an earlier enumeration found 1,254 positive-defect vertical completions counted with multiplicity. Known within-slice pair improvements discard 1,137. Direct enumeration of every star in each of the remaining 117 produced an improving star at 8 through 25 vertices. `screen_glues.py` and `glue_stars.log` reproduce the last step from the preceding pair search.
- No C₄-free graph with D > 0 within four edge toggles of either the original Q₆ witness or the new Q₇ witness resists all single-star moves. The Q₆ graph initially has 5 improvable stars and the Q₇ graph has 18. A change can alter the star test at v only if the edited edge touches v or one of its neighbors. This gives an exact filter before checking square-freeness, D and all stars. At distance four, the number of Q₆ edit sets touching all five old obstructions is 4,143,186, of which 28,745 give C₄-free, positive-D graphs. For Q₇, 14,059 edit sets touch all 18 obstructions and 90 of these give C₄-free positive-D graphs. Every survivor fails a star check. The verifier and exact counts are in `near_witness.cpp`, `near_q6.log` and `near_q7.log`.
- Targeted local optimization with star and pair moves found 100 certified completions in Q₅, 58 in Q₆ and 191 in Q₇. Counts are runs and can include repeats. All had D ≤ 0. Of 394 runs, 45 ended without certification because a pair enumeration hit its limit. The logs distinguish these cases. The targeted search supplies no completeness claim outside the exhaustive families above.

From the scratch workspace root, the edit-neighborhood runs can be reproduced with the following commands.

```sh
g++ -std=c++20 -O3 -o research-resume/erdos86-star-challenge/near_witness research-resume/erdos86-star-challenge/near_witness.cpp
research-resume/erdos86-star-challenge/near_witness 6 4
research-resume/erdos86-star-challenge/near_witness 7 4
```
