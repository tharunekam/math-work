# MO 460505: external planes through three directions

Resume the finite balanced Lobachevsky geometry problem from e7527f9a7b4f39be776c1dd2652918777c7aaa06. W102 owns operations generation 3. The existing work rules out point transitivity at (133,3,13). It leaves the unrestricted existence statement open.

Fix a root c and three distinct lines through c that lie in no common plane. Choose one point different from c on each line. The three points are distinct. If they were collinear, the plane spanned by c and the first two would contain their line and all three directions, contrary to the premise. The three selected points therefore generate a plane. It misses c and intersects each direction in exactly the chosen point. Conversely every external plane meeting the three directions determines exactly one such choice. Thus the number of external planes meeting the three directions is the product of the three punctured line sizes. At three points per line this gives eight distinct planes, one for each endpoint assignment. This strengthens the earlier two-direction coverage test.

The Lean work separates the finite-balance plane intersection theorem, the endpoint-to-plane bijection and its cardinal consequence. Additional scopes test group actions and candidate constructions. In the (183,3,21) parameter set the 91 directions and 10 directions per root plane give a projective plane of order nine. Projection of any external plane would supply a 21-point maximal arc of degree three. This is the previously published nonexistence argument for orders (2,9), DOI 10.1016/0097-3165(95)90009-8. No part of that classification is claimed as a new result.

The catalog root still requires a witness or a nonexistence proof covering all parameters.
