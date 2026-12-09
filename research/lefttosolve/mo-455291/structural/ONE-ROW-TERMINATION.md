# A linear termination bound for one-row Savage Go

On a path with \(N\ge2\) vertices, the game ends by the \((4N-3)\)-rd turn. This includes cooperative choices of any maximum-cardinality placement. On the single-vertex board both players skip forever and no stone is captured.

On a continuing move with an enemy group present, every surviving enemy group has at most two outside neighbors, since it is an interval. If the mover falls short of their allowance by \(d>0\), every survivor has at least \(d+1\) distinct liberties. Hence \(d\le1\). If there is still no enemy stone, no earlier capture could have occurred in a continuing history. Such a move has allowance one, so its deficit is also at most one. [Augmentation formula](SHORT-CYCLES.md)

Assign to each color its stone count just after its most recent turn, initially zero. On any move the mover's assigned count changes by \(1-d\) because the allowance equals one plus the stones lost in the intervening turn. On a path, the sum of the two assignments therefore increases by one on every full continuation move and stays fixed on each shortfall. Each assignment is at most \(N-1\) since a live group must have a liberty. Thus at most \(2(N-1)\) continuation moves use the full allowance.

On a board with at least two vertices the opening move uses the full allowance, and no two continuation shortfalls are consecutive. Therefore the number of continuation shortfalls is at most the number of full continuation moves. There are at most \(4(N-1)\) continuation moves. At a live position the empty placement is always legal, so a maximum-cardinality placement exists and play can stop only at an annihilating capture. That final turn gives the bound \(4N-3\). [No consecutive shortfalls](../NO-CONSECUTIVE-SHORTFALLS.md)
