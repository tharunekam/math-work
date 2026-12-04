# Higher dimension thresholds in the conditional bridge

With the same original low-height guards and the same signed-mask construction as
`ONE_SIDED_BRIDGE.md`, it suffices to have room less than B in dimensions

    j ≥ ceil(15h/4) − 5      for h ≥ 7.

This permits more room in the dimension variable than the previous threshold
3h+1 at large h. It is a conditional reduction and gives no new all-height
corridor on its own.

The capacity at depth d is the maximum allowed by the original h≤6 table and
the heights h≥7 satisfying this inequality. Past the finite prologue,
capacity increments are periodic of period 15. The independent-of-future
acceptance argument and the lower-bound clippings K=4, G=7 are exactly those
in the original bridge. For the absent-2B policy the same-phase profile
collections first repeat at depths 356 and 386, with at most 93 minimal
profiles. For the present-2B policy they repeat at 296 and 326, with at
most 149 minimal profiles. Both sweeps pass all odd-width ending-one tests.

For comparison, using j≥ceil(7h/2)−3 gives repeats 180→187 and 166→173
with peaks 245 and 268 under the same original low guards. The proof
available without these optional calculations remains the separate
original bridge.

Reproduce the two reported runs with the following Python in this directory.

```python
from sloped_bridge import check

for numerator, denominator, offset in [(15, 4, -5), (7, 2, -3)]:
    for present in (False, True):
        print(check(numerator, denominator, offset, (7, 8, 15, 19),
                    4, 7, present, 500))
```
