# Coupling all Pasch marks in one exterior plane

Fix a physical plane \(S\) and a point \(z\notin S\). Each of its 26 lines \(L\) defines the rooted plane spanned by \(L,z\). In that plane the projected directions of the three points of \(L\) admit at most one other signed line. A touching alternative fixes exactly one of the three points of \(L\); mark that point. Treat a missing or all-opposite alternative as unmarked.

For each Pasch in \(S\), all four lines give the original full signing. For its six points, try all 64 signings, allowing a local word of weight zero or the two flips specified by a mark. No signing may select exactly three local lines. Indeed, if the fourth star originally admitted an all-opposite alternative deleted by this test, its degree would be three; the other three selected stars have even degrees. The sum of four degrees must be even. The [physical three-face closure rule](quadrangle-signings.md) therefore persists under deletion of all-opposite alternatives.

Let \(r\) be the number of marked lines, \(h\) the number of marked lines that belong to three Pasches in \(S\), and \(D\) the number of Pasches on which a second complete signing survives. Allow the same mark to participate in every Pasch containing the line. The [checker](coupled-pasch-marks.cjs) obtains in a cyclic plane
\[
 D\ge r-22,\qquad 2D\ge3h-33.
\]
The first inequality is attained at every \(r=22,23,24,25,26\), with \(D=0,1,2,3,4\), respectively. In the noncyclic plane \(D\ge r-25\), and a 25-mark assignment with no second signing exists.

For the calculation represent a mark by one of four states, zero or one of the three points on the line. For each local Pasch, its table of 256 assignments is forbidden if some signing completes exactly three stars. Each allowed entry contributes minus one unit for a second signing; the units are doubled for the second inequality. Unary entries contribute one for any mark, or three for a mark on a high line. To compute the maximum, eliminate a line, replacing its incident factors by their maximum sum over its four states, for each assignment on the remaining incident lines. An induction on the eliminated variables gives exactly the unrestricted maximum over all legal assignments. The recorded maximizing states allow an independent evaluation against the original Pasch tables. The [output](coupled-pasch-marks.json) records both bounds and explicit extremal assignments. These are constraints on an actual geometry; the finite calculation optimizes the one-exterior-plane restrictions alone.
