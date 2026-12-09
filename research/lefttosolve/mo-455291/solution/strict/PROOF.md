# A Savage Go cycle with individually necessary capturing placements

Yes. On a 41 by 12 board, 458 legal turns from the empty board lead to a six-turn cycle. Every turn of the cycle captures enemy stones. The play also satisfies a strong reading of Mark Steere's self-bounding rule. For every newly placed stone in a temporarily bounded friendly group, omitting that one stone prevents at least one enemy group from being captured. [Original question](https://mathoverflow.net/questions/455291/go-variant-cyclic-or-not) · [Designer’s rules](https://www.marksteeregames.com/Savage_Go_rules.pdf)

## Board and position

Coordinates start at zero. White is A and Black is B. The first six columns form a reservoir. Divide the remaining 35 columns into five columns of width seven, and the twelve rows into two rows of height six. Assign each of the ten 7 by 6 rectangles a color in checkerboard order, beginning with B at the upper left. Each side has five rectangles. Its rectangle sharing a boundary with the reservoir is called its interface rectangle.

In an ordinary rectangle the six eyes are the points with local coordinates \(\{1,3,5\}\times\{1,3\}\). The last eye is \(e=(1,1)\). Its other 36 points are its core. In the two interface rectangles, move the eye at \((1,3)\) to \((1,4)\) and remove the additional point \(s=(1,2)\) from the core. An interface has 35 core stones, six eyes and the extra point \(s\). The only neighbor of \(s\) outside the core is \(e\). All five other eyes are mutually separate holes surrounded entirely by that core. Each color has 179 core points in total.

In the reservoir, \(P_A\) consists of the 15 points \(x<5,y<3\), the point \((4,3)\), and the six points \(x=5,y<6\). The set \(P_B\) consists of the 15 points \(x<5,y\ge9\) and the six points \(x=5,y\ge6\). Put \(a=(3,3), b=(0,8)\), and let \(X\) contain the 27 remaining reservoir points. The sets \(P_A,P_B,X\) are connected. The point \(a\) touches \(P_A\) and \(X\), and \(b\) touches \(P_B\) and \(X\). The upper interface rectangle borders only \(P_A\). The lower one borders only \(P_B\).

Immediately before turn 0, A occupies all five A cores, the five non-last eyes in each A rectangle, and \(P_A\). B occupies all five B cores and \(P_B\cup X\cup\{b\}\). In **each interface rectangle**, put a single stone of the opposite color on \(s\). This gives 227 White and 229 Black stones. It is White’s turn, with allowance five.

## The six turns

| Turn | Player | Placements | Placed | Captured |
|---:|---|---|---:|---:|
| 0 | A | \(a\) and the last eye of A's interface | 2 | 50 |
| 1 | B | \(P_B\), all 25 non-last B eyes, the four non-interface A last eyes, and \(s\) in A's interface | 51 | 205 |
| 2 | A | All 179 A core points and \(X\) | 206 | 4 |
| 3 | B | \(b\) and the last eye of B's interface | 2 | 51 |
| 4 | A | \(P_A\), all 25 non-last A eyes, the four non-interface B last eyes, and \(s\) in B's interface | 52 | 205 |
| 5 | B | All 179 B core points and \(X\) | 206 | 4 |

On turn 0, \(a\) is the sole liberty of B's 49 reservoir stones. The A interface last eye \(e\) is the sole liberty of the B singleton at \(s\). A's two placements capture these two distinct groups. Each newly placed stone that temporarily bounds its own group is essential to its respective capture. Both friendly groups gain liberties from the removals. The reverse-color reservoir group on turn 3 has 50 stones, giving 51 captures along with the singleton.

On turn 1, B fills the remaining liberty of each of A's four ordinary rectangles. In the A interface, the removal of the reservoir and the singleton on turn 0 gave the A group liberties along \(P_B\) and at \(s\). B now fills both. These actions remove four groups of 41 A stones and one group of 41 A stones in the interface. Each of the five invading B stones in the A rectangles is individually essential to the corresponding capture and becomes live upon removal. B's other new groups retain liberties before capture. A still has stones beside \(X\), and its singleton on \(s\) in B's interface retains the adjacent last eye.

On turn 2, A restores its bare cores. Four B invaders in ordinary last eyes lose all their liberties. The B invader at \(s\) in A's interface survives, with its last eye \(e\) as its liberty. Filling \(X\) makes \(P_A\cup X\cup\{a\}\) a single group with last liberty \(b\). Every newly placed friendly stone already belongs to a group with a liberty before removals. This gives the reverse-color configuration for turn 3. The same verification accounts for turns 3 through 5, including the continued survival of stones of both colors. After turn 5, both positions, the side to move and the allowance return to their starting values.

## Compulsory placement counts

Turns 1, 2, 4 and 5 use their full allowances. Before turn 0, the five B cores each have six different empty liberties. None can be captured by five placements. Each of the 25 non-last B eyes and the four ordinary last B eyes is enclosed by a surviving B core. Placing in the last B-interface eye would join the A singleton already at \(s\), filling a two-point chamber whose entire boundary is also in its surviving B core. All thirty B eyes are thus unavailable.

The four non-interface A last eyes are unavailable as well. Filling any of them would leave a completely filled A group with every outside neighbor in a surviving B core. Of the initial 36 empties, only \(a\) and the A-interface last eye remain. They are legal together, proving that two is maximal even when all possible captures, including winning plays, are considered. The same argument applies on turn 3. The checker enumerates every one of the 443,704 subsets of at most five initial empty points on each shortfall and finds exactly one empty move, two single-stone moves, and one two-stone move. [Verification](verification.log)

## Reaching the cycle

Remove the Black core stone at \(v=(22,3)\) from the stated diagram, and place an extra White stone in its adjacent Black eye at \(h=(23,3)\). This is an ordinary rectangle. The added White singleton has exactly one liberty, \(v\). Both colors' other groups remain live. There are 228 stones of each color.

Any live position with equal color counts can be built from the empty board by adding its stones alternately, one at a time. A component in a partial coloring either meets a still unplayed point of its final same-color group or already contains that whole group and retains a final liberty. Thus all partial groups remain live and each player uses the full one-stone allowance.

After those 456 singleton moves, Black plays \(v\), capturing only \(h\). The board is now the stated diagram, with White entitled to two placements. White performs turn 0, using both placements. The resulting position, with Black to move at allowance 51, returns after turns 1, 2, 3, 4, 5 and 0. This gives the required reachable, indefinitely repeatable cycle. [Full certificate](certificate.json) · [Coordinate and per-stone verifier](verify_strict.py)
