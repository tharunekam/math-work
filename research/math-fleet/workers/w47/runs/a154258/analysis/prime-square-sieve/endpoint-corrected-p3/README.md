# Corrected directed enclosure for the hybrid conditional P3 margin

W47, December 9 UTC. This is a repair to the exact scalar verification, and a strict numerical improvement to the conditional implication in b8fee20c855af17f13cef9bfbcf95b6e8a058e44. It is not a new distribution theorem, an unconditional P3 proof or a Lean theorem.

## Audit finding

On a cell [s0,s1]=[(i-1)/K,i/K] above s=3, the dimension-one upper sieve function satisfies
s1 F(s1) = s0 F(s0) + integral_{s0}^{s1} f(t-1) dt.
Because f is increasing, the lower sum uses f_L(s0-1), whereas the upper sum must use f_U(s1-1). The archived verifier 5f6fc305062343ba77348ee9fef5176aa5b34892 used f_U(s0-1) for the upper update. That expression is not justified as an upper endpoint enclosure. This is an actual numerical-certificate defect, not evidence that any mathematical inequality failed.

The repaired recurrence uses
  FL[i] = floor(((i-1) FL[i-1] + fL[i-1-K])/i),
  FU[i] = ceil(((i-1) FU[i-1] + fU[i-K])/i).
For the lower sieve function, (s f(s))'=F(s-1) above s=2; since F decreases, its lower and upper endpoints respectively use FL[i-K] and FU[i-1-K]. The known monotonicity clamps preserve enclosure. The dimension-two delayed H recurrence, normalization, strict reserve and inherited Euler exponential enclosure are unchanged. All integration cells use the upper sieve values at the right endpoint and the nonnegative weight at the left endpoint. The new verifier is c8556607d548013e5ca02ad19aeaa9c1215f6d99, executed receipt c99972355cab5eddc9dc9288c54f62635d218742.

## Repaired margins and improved parameters

All four previously successful rows pass again under the corrected upper recurrence, with margins (scale 10^18) 532088124934580, 377875830759990, 567121027934761, 679317468254913. The four new rows also pass:

| EH(theta) | A | a | b | c | corrected margin times 10^18 |
|---|---|---|---|---|---|
| .70607 | .70595 | .13600 | .70388 | .68043 | 335580524993470 |
| .70611 | .70599 | .13800 | .70273 | .68046 | 337934877730396 |
| .70817 | .70805 | .15000 | .69777 | .68286 | 354789871088874 |
| .71635 | .71623 | .17000 | .69533 | .69255 | 364245583418521 |

The support reserve A+.0001<theta holds strictly (gap .00002). The previous fixed-error reserve eta=.00001 is unchanged. Under the inherited analytic transfer and EH(theta) assumptions, the same squarefree, private, nonaxis P3 conclusion follows. Under the weaker signed doubly averaged deficit condition, use these corrected margins in place of the earlier ones; the positive product-measure and deletion-resilience argument is unchanged. The signed condition is not established unconditionally. This repair certifies precisely the eight rows in the new receipt, not every historical verifier using the old recurrence. Do not file this auxiliary numerical result as a registered solution.
