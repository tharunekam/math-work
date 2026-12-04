# Independent review: hard five-phase header timing

Reviewed the frozen source-local plan HARD_CAUSAL_HEADERS.md (SHA256
15812a53e9af93b9fdfc4f977cbb64334bed88a7d69de4c6a04d52c10f394893),
its constructor hard_causal_headers.py (6ff396ab1df95cc9411ccd6c6cd2f71d1e0736c973ff5bf3afc89907a9d81a09),
and FLAT_GAME_HANDSHAKE.md (52dab5ee50203284184d982ec29547ff9c0c8c1e2c9a9b567eb8e4dcbcae1dc4).
I found no hidden future-index commitment in the conditional reader plans for
common hard signatures and flat second profiles at height one or two.

* A's initial plan queries current local quotas and the common maximum-
  multiplicity flag already fixed in the payoff. The recursive FS and SF
  instructions specify how to handle a shared child only when its own
  quotas become available. Neither a, q nor s is needed at A's root.
* B's first BC-only superblock contains a marked leaf and is distinct from
  the eventual shared branch. Thus the first B cut can grant C both right
  turns before B needs the nonlocal selectors a,s. At B's shared branch
  the right AB quota bounds the whole AB-X word; a and s depend on that
  word and the previously fixed flag, not on a future prediction by C.
* C's two independent finite predictions require both right quotas at its
  branching header. They fix q and (p,t) before any index of that header
  has been supplied. The quantifiers in predictBeforeSharedHeader put the
  common subsequence and predictions before the universally allowed
  reader plan, so choosing the plan from both predictions is legitimate.

The common hard signature and flats are prior hypotheses of the local
payoffs. Three independent applications of prediction cannot manufacture
their agreement. Likewise the calculated tags do not by themselves advance
the physical Builder through mandatory or plain subtrees, preserve the
recorded-history condition through every subsequent reduction, or align the
three final endpoints. The reader plans establish a conditional header
compatibility statement, not H3 triangle-freeness or the original partition
relation. Newer kernel-checked cursor and finish primitives should be
attached at this boundary rather than treated as proving the entire run.
