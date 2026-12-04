# Savage Go and placement shortfalls

A reachable position on a 3 by 2 board disproves the claim that every number of simultaneous placements between zero and the number of empty intersections is legal. It also shows why counting all stones on the board plus the next player's allowance cannot by itself prove termination. The unrestricted cycle question remains open in this checkpoint. [Original question](https://mathoverflow.net/questions/455291/go-variant-cyclic-or-not) · [Designer’s rules](https://www.marksteeregames.com/Savage_Go_rules.pdf) · [Proposed upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/1729a7ed1dfa3a11a4e0b24c3a992c80416f7036/statements/mo-455291.lean)

## A reachable gap

Number the top row from 0 to 2 and the bottom row from 3 to 5. Starting from the empty board, play Black 5, White 4, Black 3, White 1. All four turns use their full allowance and capture nothing. Black must now skip. The two empty top corners, 0 and 2, are each the only liberty of their respective neighboring Black stones. Filling either one alone kills that Black group and leaves the three-stone White group alive. Filling both simultaneously captures all White stones and is legal in the unrestricted size test, but exceeds the allowance of one.

| Top row | 0 empty | 1 White | 2 empty |
| --- | --- | --- | --- |
| Bottom row | 3 Black | 4 White | 5 Black |

The independent coordinate-based checker records the legal sizes as 0 and 2 and the sole legal turn as the empty placement. Its bit masks are 40 for Black and 18 for White. On 3 by 3 and larger boards the shortfall can exceed one. Thus the sum of current occupancy and allowance may *decrease* on a reachable turn. [Independent replay](shortfall-3x2.json)

## What a shortfall forces

Fix the old enemy stones. Their complement splits into connected components. Let a legal simultaneous placement of greatest allowed size leave some allowance unused, with old empty points still available. Let H be the original empty points left unfilled, before removing any captured stones. Each component containing an element of H contains exactly one. Moreover, no such component touches a captured enemy group.

To see this, assume two unfilled points h and h' lie in the same component of the complement of the enemy stones. Add h to the placement. Enemy groups already captured remain captured. Any friendly group in that component has a liberty because h' is still empty. Follow a path in the component toward h' until it first leaves the friendly group. Placing h changes no friendly group in a different component, and removing more enemies can only provide more liberties. The new placement is legal and still within the allowance, contradicting maximality.

If a component has a single unfilled point h and touches a captured enemy group, adding h fills the whole connected component with friendly stones. Its boundary against the captured enemy supplies a liberty when removals occur. The same contradiction proves the second assertion. Also, each enemy group surviving this turn has at least two liberties in H. If h were its only liberty, filling h would capture that group and supply the newly filled component with a liberty at their shared boundary.

A second observation supplies exact test positions on larger rectangles. Any coloring with live groups of both colors and equally many stones of each color is reachable with Black to move and allowance one, provided stones are added alternately from that coloring and the prescribed position contains either a positive number of stones or is the empty board. Every partial monochromatic component either meets an omitted stone of the same target component, which is currently empty, or is the whole target component and retains a target liberty. Consequently every prefix is legal, no stones are captured, and every move uses its full allowance. The corresponding construction with one extra Black stone ends with White to move.

## Finite searches

The C++ search works with two coordinate bit masks, the player to move and the allowance. Each transition enumerates legal simultaneous placements and keeps only those of maximum cardinality within the allowance. Winning moves count when choosing the maximum, then leave the continuation graph. The search identifies states under rectangle symmetries and interchange of side names together with the turn, and tracks whose turn suffers a shortfall. A second program flood-fills each stone group with sets of coordinate pairs, enumerates placements in descending order by cardinality, and topologically sorts the absolute state graph without symmetries.

| Board | Reachable state classes | Surviving edges examined in the quotient search | Shortfall classes | Largest shortfall | A later shortfall by the other color |
| --- | ---: | ---: | ---: | ---: | --- |
| 3 by 3 | 732 | 2,338 | 27 | 2 | None |
| 4 by 3 | 30,850 | 150,111 | 812 | 3 | None |
| 5 by 3 | 718,022 | 5,368,619 | 8,467 | 3 | None |
| 4 by 4 | 1,032,953 | 8,718,348 | 11,696 | 3 | None |

The table covers all reachable states on those boards, and the search found no cycle with a capture. The independent program found all 225 states and 410 edges on 3 by 2 and all 5,308 states and 16,593 edges on 3 by 3. It removed all vertices by topological sorting on both boards. [3 by 2 result](independent-3x2.json) · [3 by 3 result](independent-3x3.json)

The computational observation suggests that no game with continuing play can have a shortfall by each of the two colors, even on widely separated turns. On any turn with full allowance, the mover's post-turn count rises by one relative to its own preceding post-turn count, because the allowance replaces every stone captured in the intervening enemy turn and adds one. A continuing cycle would force both colors to experience shortfalls. Proving the invariant on arbitrary boards would therefore rule out capture cycles. The component argument above describes the instant of a shortfall. Its persistence through subsequent arbitrary moves remains unproved.

## Reproduction

```sh
g++ -std=c++20 -O3 search.cpp -o search
./search 4 4 1400000
python3 replay.py 3 2 32 16 8 2
python3 replay.py 3 3
```

In the explicit replay, each argument following the two dimensions is the bit mask of one complete turn, with bit index x + width × y. The C++ state limit exceeds the number of quotient states on every board in the table. A run printing `state_limit reached` is incomplete and contributes no exhaustive negative result.
