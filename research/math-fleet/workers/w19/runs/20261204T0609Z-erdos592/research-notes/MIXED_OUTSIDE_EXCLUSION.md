# Outside wins in the mixed-height root game

The physical program `W19LimitStagePairs.rootChoice` opens with a Builder move choosing a finite depth. It runs the root script at that depth and returns the actual value in the corresponding row of the first limit carrier. For any strictly increasing clock and any floor, a triangle-free graph on that carrier excludes a winning outside-only edge payoff for the mixed root pair.

The stronger theorem `W19MixedOutsideTriangle.outsideTriangle` produces three common vertices for any winning payoff that rejects the invalid terminal and requires the outside terminal direction. Its graph specialization is `W19MixedOutsideTriangle.outsideExclusion`.

## Selecting the three depths

The two views of A share their first Builder height. With a positive left quota, they use the same physical opening through A's first marked leaf. B can then choose its height on both incident plays. At this point AB is right-active and BC is left-active. The Builder property in each position holds eventually on the common clock, so the two choices can agree above both floors. The middle descent uses B's actual finite height, independently of A's.

After B's shared leaf, the exhausted AB game contributes a promise to the active AC game. When AC and BC are both right-active, C's two independent height requirements can be met at one further Builder move. At that point the finite third-owner completion applies at C's chosen height. If A completes earlier, unary transfer on the entire unopened mixed root supplies the needed common endpoint during the remaining BC play.

Whenever a left-active owner can open with zero quota, its physical program is plain. Completing that plain program produces one vertex with a unary neighbor condition forced along the entire mixed root. The force-to-keep transfer for this root preserves the condition on both endpoints of the original winning game, closing a triangle. Thus the theorem also covers zero quotas.

The proof uses the accepted Erdős 591 game and finite outside argument of @aliuyar1234, upstream commit `618a8ba165fb9d0097808c5bf546444d1790f289`, and the W19 finite cursor lemmas. It verifies the outside direction at the mixed root. The inside direction constitutes a distinct remaining obligation in the Erdős 592 classification.
