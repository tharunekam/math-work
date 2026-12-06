# An equivalent autonomous formulation of Rule 30 reduction R2.H2

Hee-San’s [canonical R2 reduction](https://github.com/lefttosolve2/open-math-agents/blob/f9ff0efb5ed636f4c853c48b9ca2b80dac647ca7/reductions/Rule30.centerColumn_not_eventually_periodic.R2.lean) asks whether every finitely supported forced western half breaks the black-time law for every periodic driver with isolated black ticks. At such a tick the following driver is white. Failure of a witness makes the western boundary black. Thus the imposed driver has no effect on the western update at any time. For a general driver, the additive forcing is exactly the consecutive-black indicator.

H2 is equivalent to the following statement. Start from any finite western row, keep its eastern wall white, and sample its boundary in any arithmetic progression of stride at least two. Some sampled value is white. For the reverse implication, any hypothetical all-black progression supplies a one-pulse-per-period driver for which the original law never fails. Passing to a later time preserves finite support. The Lean source carries both implications with the original H2 declaration; its stock check is pending.

The finite audit checked 4,063,232 progressions covering every initial western row below width 12, starting times 0 through 31, and strides 2 through 32. The largest number of initial black samples was 19. The unrestricted arithmetic-progression assertion, hence the original H2, is open.

The sponsor previously formulated one-pulse zero-wall sampling for every period and phase. This worker relates that family to all isolated periodic words in Hee-San’s H2. [Prior theorems and indexing](source-comparison.md)
