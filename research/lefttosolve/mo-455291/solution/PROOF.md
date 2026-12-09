# A reachable six-turn cycle in Savage Go

Yes. On a 41 by 12 rectangle, the players can reach a position that returns after six turns, with captures on every turn. The side to move and the next allowance return along with both sets of stones. The two turns played below allowance each place two stones out of five. [Original question](https://mathoverflow.net/questions/455291/go-variant-cyclic-or-not) · [Designer’s rules](https://www.marksteeregames.com/Savage_Go_rules.pdf)

The following coordinates start at zero. White is denoted by A, Black by B. A **core** is the set of ordinary board points specified below. An **eye** in the description is simply one of six designated interior points surrounded by its core.

## The board

The leftmost six columns form a reservoir. Divide the remaining 35 columns into five columns of width seven, and the twelve rows into two rows of height six. This makes ten 7 by 6 rectangles. Assign them to B and A in checkerboard order, with B in the top left rectangle. Each color has five rectangles. Call the rectangle of each color touching the reservoir its **interface rectangle**.

In local coordinates in a 7 by 6 rectangle, the six eyes are
\[
\{1,3,5\}\times\{1,3\}.
\]
The other 36 points form its core. Its *last eye* is \((1,1)\). A core is connected. Every eye is isolated from the other eyes and has only core points as its neighbors. Adjacent rectangles have opposite colors.

Partition the reservoir \(0\le x<6,\ 0\le y<12\) as follows.

| Part | Points | Size |
|---|---|---:|
| \(P_A\) | \(x=5,\ y<6\), together with \(x<5,\ y<3\) and the point \((4,3)\) | 22 |
| \(P_B\) | \(x=5,\ y\ge6\), together with \(x<5,\ y\ge9\) | 21 |
| \(a\) | \((3,3)\) | 1 |
| \(b\) | \((0,8)\) | 1 |
| \(X\) | The remaining points of the reservoir | 27 |

The three sets \(P_A,P_B,X\) are connected. The point \(a\) touches \(P_A\) and \(X\), and \(b\) touches \(P_B\) and \(X\). The entire reservoir boundary adjoining B's interface rectangle is in \(P_A\). The boundary adjoining A's interface rectangle is in \(P_B\).

## A six-turn return

Immediately before turn 0, A occupies the five A cores, the five eyes other than the last eye in each A rectangle, and \(P_A\). B occupies the five bare B cores and \(P_B\cup X\cup\{b\}\). White moves with allowance five.

| Turn | Player | Placements | Number | Captures | Next allowance |
|---:|---|---|---:|---:|---:|
| 0 | A | \(a\) and the last eye of A's interface rectangle | 2 | 49 | 50 |
| 1 | B | All of \(P_B\), the five non-last eyes in each B rectangle, and the last eye of each of the four other A rectangles | 50 | 206 | 207 |
| 2 | A | All five bare A cores and all of \(X\) | 207 | 4 | 5 |
| 3 | B | \(b\) and the last eye of B's interface rectangle | 2 | 50 | 51 |
| 4 | A | All of \(P_A\), the five non-last eyes in each A rectangle, and the last eye of each of the four other B rectangles | 51 | 206 | 207 |
| 5 | B | All five bare B cores and all of \(X\) | 207 | 4 | 5 |

On turn 0 the entire B reservoir group \(P_B\cup X\cup\{b\}\) has a single liberty, \(a\). Placing there captures its 49 stones. A can simultaneously fill its interface rectangle's last eye because the removed \(P_B\) supplies that rectangle with liberties. Every other A rectangle retains its last eye.

On turn 1 B reoccupies \(P_B\), taking away A's interface liberties. B fills the other four A last eyes, removing the stones in all five A rectangles. These consist of 180 core stones and 26 eye stones. A's reservoir group \(P_A\cup\{a\}\) survives beside \(X\). B's rectangle groups each retain their own last eye. The newly placed solitary B stone in each of four A eyes has the removed A core as a liberty. B's reservoir group retains a liberty at \(b\).

On turn 2 A restores the five cores without filling any A eyes. Each of the four isolated B invaders has lost every liberty and is captured. Filling \(X\) joins the A reservoir stones to form \(P_A\cup X\cup\{a\}\), with sole liberty \(b\). The five B groups remain alive. This gives the color-reversed configuration for turn 3. Repeating the same argument with the roles reversed accounts for turns 3 through 5. The asymmetry in the reservoir sizes gives captures of 50 on turn 3 and placements of 51 on turn 4.

Thus every move is legal and leaves enemy stones on the board. The last turn restores the specified pre-turn-0 position with White's allowance five.

## Why two is maximal

It suffices to check turns 0 and 3, since all other placements attain the allowance. Before turn 0 the initial empty points are the thirty eyes of the five bare B cores, the five last eyes of the A rectangles, and \(a\). Each B core group has at least six different empty liberties. No placement of at most five can capture it. In particular A cannot place in any B eye, since such a stone would have no liberty after the move.

The remaining possible points are \(a\) and the five A last eyes. Filling a non-interface A last eye leaves a completely filled A rectangle. Its outside neighbors are surviving B cores, except at board edges. It would have no liberty. This excludes the four non-interface last eyes. At most the two prescribed points remain. The interface last eye becomes legal when the simultaneous placement on \(a\) captures the reservoir group. The same argument applies on turn 3 after swapping colors. The exact checker independently counts one legal set of each size zero, one and two, among all 443,704 subsets of at most five initial empty points on each turn. [Verification log](verification.log)

## A path from the empty board

The pre-turn-0 arrangement has 229 Black stones and 227 White stones. In the top rectangle of macro-column two, counting from zero, its eye \(h=(23,3)\) is empty. The adjacent point \(v=(22,3)\) is Black. Modify the arrangement by removing the Black stone at \(v\) and placing a White stone at \(h\). The two sides now have 228 stones each. The added White singleton has sole liberty \(v\), and both colors' other groups are live. The affected Black core retains its other eyes; deleting \(v\) also gives each resulting component adjacent to \(v\) that liberty.

Any finite live coloring with equal numbers of stones admits a no-capture construction from the empty board. Alternate Black and White, each time adding any unused stone of that color from the target. Every component of a partially placed color either touches an as-yet unplaced stone from the same final group, or equals that whole group and keeps a target liberty. Hence no group of either color dies at any step. The allowance remains one, and each move uses it.

Apply this to the 228/228 coloring. On the following Black turn, place \(v\), capturing just the White singleton at \(h\). White now sees the prescribed pre-turn-0 board with allowance two and plays the indicated two-stone turn 0. The resulting position has the same board, Black turn and allowance 50 as the position after turn 0 in the table. Starting there, turns 1, 2, 3, 4, 5 and 0 form the six-turn cycle. This produces 458 setup turns followed by a repeatable sequence with six nonterminal captures per period. [Coordinate checker](verify.py) · [Complete machine-readable certificate](certificate.json)
