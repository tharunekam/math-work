# A bound on patterns at a fixed depth from the actual left edge

Suppose a comparison history follows Rule 30 for n ticks. At each of its
last n times require a word 010 to start among the next S sites to the
right of each position. At its first time require a black cell in every
S consecutive positions. For example a spatially S-periodic background
qualifies if each of the last n phases contains 010 and the first phase
is nonzero. No time periodicity is required.

Let T be the final age of the actual single-cell seed, let C be a
nonnegative integer, and start the comparison at position a = -T+C.
For every n≤T with C+S≤2n, these histories cannot agree on a block
of length L≥S+(S+1)n starting at a. In particular choose
n=ceil((C+S)/2). This is a bound independent of the final age T
once T≥n.

Indeed, if images agree on the inclusive interval [a,b], every p
in [a-1,b-S-2] has a marker start q with p<q≤p+S. All image sites
p+1 through q+2 lie in [a,b]. The sponsor's one-step inverse marker
lemma therefore makes the predecessors agree at p. After n inverse
steps the guaranteed agreement interval is [a-n,b-(S+2)n]. Its
length is L-(S+1)n, at least S. Its first S sites end at
-T+C-n+S-1 < -T+n, before the singleton's left edge at age T-n.
They are all white in the singleton but include a black cell in the
comparison row. This proves the bound.

The single-step inverse is adapted from WolframInstitute/Rule30PrizeKit
at 9cf48d591785a51168f591c763de379ae7bb22b6, Preimages.lean, Git blob
f6830215f6c846251187be41397a491a09fa4a90. The finite-seed support
theorem used here was checked in w21's 39-declaration receipt. The
assembled argument has independent index review; its new Lean sources
are submitted as research drafts until a matching check passes.

An immediate application excludes arbitrarily long copies of either
stationary alternating spatial stripe starting at any fixed left-edge
depth. Both stripes have S=2. This does not exclude a *temporally*
alternating center column. There is no argument here that a periodic
center forces a qualifying spatial match, or that every temporally
periodic background has an inverse marker in each phase.
