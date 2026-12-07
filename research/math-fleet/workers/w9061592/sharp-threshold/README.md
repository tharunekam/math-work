# Sharpness at eight points

The full registered upper bound is in upstream PR #221644. Here Lean checks a concrete seven-point integer realization with no four-cap, no five-cup and no five-point polygon satisfying the chord condition. It also checks an eight-point integer realization with exactly one witness. The coordinates in each example have distinct horizontal coordinates and every increasing triple has a nonzero determinant.

The eight points are (0,0), (3,14), (5,3), (6,4), (7,1), (8,7), (12,2) and (15,2). Numbering points from 1 through 8 by horizontal coordinate, the unique five-set is {1,2,3,4,6}. Its counterclockwise hull order is 1,3,4,6,2. An independent direct enumeration checks all 1,232,944 assignments satisfying the four-sign axioms. Of these, 77,561 exclude four-caps, and 12,384 also exclude five-cups. Each of those 12,384 has at least one witness; exactly 822 have one.

The geometric proof in NineExtension.lean adjoins a new greatest point with all incident ordered triple signs false. A convex five containing that point would force a forbidden four-cap among the original eight. A five consisting entirely of old points has the desired chord property. Its kernel receipt gives this independent implication from the earlier nine-point theorem.
