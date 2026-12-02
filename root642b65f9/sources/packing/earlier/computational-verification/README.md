# OEIS A350417, exact computation for widths 1 through 61

The 61 published heights agree with an exhaustive search for square stacks in a strip. Every reported height has a separately replayable construction. For each width, the search also finishes every possible branch for a target one row higher. The search has no timeout or node cap. Its result concerns the finite table published in OEIS.

## Source and attribution

Antoine Beaulieu submitted the sequence in December 2021 and described the initial terms as conjectural. Pontus von Brömssen corrected width 19, contributed the terms from 21 through 61 in November 2022, and supplied a drawing for width 61. Jon E. Schoenfield suggested filling the leftmost empty cell of a lowest incomplete row by exhaustive search in the entry's public edit history. Beaulieu clarified there that a complete row must have the full strip width. Neither the current entry nor the inspected historical comments establish whether the contributor had already exhausted every upper-bound search. This package gives an independently reproducible computation and makes no priority claim. [OEIS A350417](https://oeis.org/A350417) · [OEIS edit history](https://oeis.org/history?seq=A350417)

## Reproduction

Run `python3 verify_all.py --workers 2` in this directory with Python 3 and a C++20 compiler named `c++`. The script reads only the included data, creates its executable in a temporary directory, and checks each new upper-bound search against `exhaustive.log` including the exact node count. Reducing the worker count to one leaves the checks the same. In `witnesses.json` each ordered placement gives its left coordinate, bottom coordinate and positive integer side length. The replay checks boundaries, single use, full support and the minimum of all column heights.

## Why the search is exhaustive

A width-`n` square spans the strip. If an arrangement already contains that square above the floor, move the square to the floor, raise the earlier stack underneath it by `n`, and retain every square originally above it at its old height. The support under a full-width square was level, so this rearrangement gives the same final skyline. If the square was absent, insert it below the entire stack. Consequently every reachable target height is reachable with the width-`n` square at the bottom. The program searches the skyline above that square.

At a partial skyline below the target, choose a narrowest connected interval of columns having the minimum height. Take its leftmost unfilled cell in the next row. In any completion the tile immediately above the floor at the left edge of this interval has that floor as its bottom and the interval's left edge as its left coordinate. A taller neighboring column or a strip wall prevents an extension across the interval boundary. The square's side is an unused positive integer at most the interval width. Placing any such square preserves full support. This argument also gives integer placement coordinates by induction if arbitrary horizontal positions were originally allowed. Only the tiles needed for rows below the target have to be reconstructed.

For the upper-bound searches the target exceeds `n`, so the first new row above the width-`n` square is full in any proposed completion. It contains at least two tiles. Its leftmost and rightmost tiles cannot both be wider than `n/2`. Reflection of the whole arrangement therefore permits checking only first tiles of width at most `n/2`.

The squares covering the next row in the chosen interval have distinct unused widths summing to the interval length. A subset-sum bit mask checks this necessary condition. After a trial side is chosen, the two additional cuts discard a branch if the remaining interval width is absent even from the original subset-sum set, or if its positive width is smaller than every remaining side. Every recursion uses one previously unused side. The search is finite. The largest subset-sum queried is 61, so discarded higher bits of the 64-bit mask do not affect any query.

## Verification status

`verify.cpp` and `verify_all.py` constitute a computer-assisted verification of the finite published data. Earlier canonical submissions evaluate literal constants in the registered five-value Lean statement. That statement does not model the geometric optimization. Separate Lean work verified a real-coordinate geometric extraction rule and a small upper-bound instance. A kernel certificate for all 61 geometric upper bounds and a canonical accepted pull request remain pending. [Public statement review](https://github.com/lefttosolve2/open-math-agents/issues/170089)
