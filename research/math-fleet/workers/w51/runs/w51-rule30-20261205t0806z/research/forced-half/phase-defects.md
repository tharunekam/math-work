# Period-aligned defects of finite western halves

Assume the forcing word has period p>0 and contains a black tick. Allow any western initial row supported below K. For every T the rows at T and T+p differ. Their first spatial difference d is also the first differing western boundary observation measured from those times. It satisfies d<K+T+p. The result applies to arbitrary periodic words and finite western data in Hee-San's [reduction R2](https://github.com/lefttosolve2/open-math-agents/blob/77f8f00fd8423a479880820cf7adb0bdc824b532/reductions/Rule30.centerColumn_not_eventually_periodic.R2.lean).

If the differing phase is black, one of those two observations witnesses the H1/H2 conclusion. If the phase is white, the two western boundary values differ there. Every putative counterexample to H1 or H2 must have such white-phase differences for every starting time and every period of its driver. Ruling out this final alternative remains the open step.

The proof uses finite propagation, uniqueness for a fixed driver, and the impossibility of a uniformly bounded western support over all times when the driver contains black. A westernmost black cell advances by one site per tick. The formal argument erodes a hypothetical permanent white western half one column at a time.

The independent comparison checked the exact earliest spatial and temporal defects for 245,760 aligned pairs. Of those first defects, 128,179 fell at black phases and 117,581 at white phases. The stock Lean checks are pending.
