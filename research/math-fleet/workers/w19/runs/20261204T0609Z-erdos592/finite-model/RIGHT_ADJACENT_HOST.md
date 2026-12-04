# A right-adjacent maximum at arbitrary depth in the gap list

Let X=P++[h]++S and Y=Q++[j]++R with |Q|=|P| and |S|=|R|+1.
If h is a maximum of X and j≥h, every positive inside game with exactly
these Architect records and a winning root strategy has an exact triangle.
P, Q, S and R otherwise vary freely over ternary heights.

W19MiddleHostTriangle.realize builds the three physical owner trees.
A's gap h hosts the complete second-lane X profile. B's gap j hosts
the complete second-lane X profile and a closing gap j on the first lane.
C joins two copies of Y at one shared leaf. C exhausts as its two
incident games return control, at which point A and B may still have
leaves. W19MiddleHostTurns.ordered handles these two nonempty suffixes.

W19MaskWord.ordered independently proves that a finite sequence of
(owner,mask) pairs can be replayed on any three trees if each local turn
is legal, every owner occurs, C's masks match exactly, and A's and B's
masks have the prescribed prefixes. W19HeardPivot.root supplies the
root opening with a freely chosen first-lane prefix and common pivot.

Thus a triangle-avoiding winning fixed-record pair forces every existing
right-adjacent Y[q] strictly below any globally maximal X[q].
