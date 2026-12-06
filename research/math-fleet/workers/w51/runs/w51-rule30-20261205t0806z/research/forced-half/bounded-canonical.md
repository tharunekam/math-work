# Finite isolated-driver coverage

For a prescribed initial integer word, the white-wall certificate tests 32 starting phases under each stride from 2 through 32. It covers the first 20 observations on each progression. The horizon 450 includes exactly ticks 0 through 449. The two numerical extremizers are seeds 66 (first white at 449 under phase 15 and stride 31) and 1460 (19 initial sampled black ticks under phase 16 and stride 21).

Under an arbitrary isolated driver, absence of a witness before the horizon forces the western boundary to be black at every black driver tick. The eastern forcing is then masked. Induction identifies the whole western half through the horizon with the white-wall trajectory of its packed initial word. A certified white observation on any repeated black phase contradicts that agreement.

The abstract theorem covers every isolated nonempty periodic driver, including nonprimitive periods and drivers with several black phases. With the finite certificate for all 4,096 width-12 words, it yields a witness before 450. The independent folded numerical replay checks all 126,976 stride words against 4,063,232 direct progression tests. The conditional transfer theorem exposes the finite table as a hypothesis. A separate catalogue supplies that hypothesis using 256 ordinary-kernel tiles, 16 seeds per tile, with balanced joins over all 4,096 seeds. The complete bounded statement has no table hypothesis in its signature. Both the preflight and the full catalogue await the pinned compiler. The unrestricted R2.H2 remains open.

The canonical reduction is due to Hee-San. [Exact upstream source](https://github.com/lefttosolve2/open-math-agents/blob/f9ff0efb5ed636f4c853c48b9ca2b80dac647ca7/reductions/Rule30.centerColumn_not_eventually_periodic.R2.lean)

The sponsor already provides an arbitrary-period bounded-width checker and stronger period-two results through width 52 in the kit, with a width-56 off-tree calculation documented there. [Prior certificate comparison](source-comparison.md)
