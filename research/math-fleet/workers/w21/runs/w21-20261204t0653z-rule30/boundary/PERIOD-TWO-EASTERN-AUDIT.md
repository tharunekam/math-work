# An eastern repetition test and the limitation of the western clocks

**Current status.** No uniform period-two exclusion follows. This note
locates exactly which additional assertion about the *actual* alternating
drive would suffice. It makes no independent priority claim.

Under a black-first alternating center from some time T, let X be the
western integer at T, of positive bit length m. The effective left
injection vanishes, so the subsequent western rows are F^j(X), where
F=zeroStep. Their bit lengths are m+j. Their low-bit trace is 1 at
even j and the complement of the driven eastern gate u_R(s) at odd
j=2s+1. Here R consists of the actual eastern cells at T. These are
the established reflected/left and right-channel reductions in
Rule30DrivenLeftComplexity and Rule30PeriodTwoSideways.

Let two gate blocks of length L start at white-phase indices s<t and
agree. The corresponding two western low-bit traces agree for 2L
consecutive ticks. Left permutivity (the existing exact phase bijection)
implies that F^(2s)X and F^(2t)X agree in their low 2L bits. If
m+2t <= 2L, those bits include the entire two finite integers; they
would be equal, contrary to their different bit lengths. Thus any
coupled finite X must obey

    m >= 2(L-t)+1

for *every* such echo. In particular, if the supremum of L-t over the
echoes of the actually driven R is infinite, no finite western row can
couple to it. It would suffice to prove this for every actual eastern R
at a proposed onset; proving it for every finite R would be stronger.
This is a direct specialization of known trace-repetition and bit-growth
bounds, not a new characterization of all possible center periods.

For R initially all white, 154 exact gate bits give the echo s=1, t=8,
L=145; the next bits differ (1 versus 0). This rules out any coupled
western integer with at most 274 bits for that *one* right half. It
does not rule out longer rows. Before 32,768 white steps the largest
observed L-t remains 137, already attained by the early echo. The same
finite search encounters no evidence that repetition excess is unbounded
for the all-white R. It is not a counterexample to the sufficient
condition. The prior sideways source reports finite truncation/death
experiments with this R up to width 300.

Reproduction of the exact 154-bit prefix: start Y=0. For each white-phase
index first set Y=((Y<<1)|1) xor (Y|(Y>>1)), record Y mod 2, then set
Y=(Y<<1) xor (Y|(Y>>1)). The SHA-256 of the 154 raw bytes 0/1 is
c1945e4f6cba06874a846b0ee70ec56ddaff43c0087c4f0cdf70ef418040a549.
Known R31 and R495 ether traps give eventual periodic gates and hence
unbounded repetition excess, but do not imply the same for all finite R.

**Why unbounded left clock periods do not supply the missing echo.**
With arbitrary wall bits, every nonzero finite west row gains one
bit of length per tick. For each fixed k, once its leading k bits exist
they evolve by J=(X>>2) xor ((X>>1) or X), independently of all later
wall bits. J preserves the highest black bit, hence the k-bit window's
eventual finite cycle consists of integers of exactly k bits. If their
cycle periods for unbounded k had any common bound, some common multiple
q would yield J^q-fixed integers of arbitrarily large bit length.
Yet J^q has radius 2q and is permutive in its highest input bit. Fixed
profiles obey a deterministic successor rule on 2^(2q) windows; a
finite profile must eventually reach the zero window and so its length
is bounded in terms of q. Therefore the leading-band periods are
unbounded even for an imposed alternating center, without imposing its
compatibility with the east. This reasoning is the known finite-state
backward-profile method, not a new proof of the published theorem.
The genuine gap is a bound using the matching of the *actual* gate
with the western return trace at the moving observation depth.

**Source scope.** Nersissian, arXiv:2609.25077, gives the unbounded left
band periods (reflected Rule 86). Sponsor kit 9cf48d59 module
Rule30PeriodTwoSideways, Git blob 80399fbe561f2515e041ae8b8db6a12ce954be88,
forms the unique candidate infinite western row Psi(R) and gives the
exact first-depth mismatch and absorption criterion. The independent
lhallee/rule30-open source a3b4a64f8423bbc8380149a021f39e528b4ea189,
Rule30Open/PeriodTwo/ChannelLanguage.md, blob
0fe8c7cb148827b98e4bfe0b7b5cf1021f4cbd27, proves eventual entrance
into a 2,436-window channel by white step 20. Q01Right(14), exclusion of
every finite absorbing left row, is a remaining hypothesis. The
reported 3/5-gap regime, positive-entropy window relaxation and known
ether/period-seven behavior are not proofs of a uniform echo.
