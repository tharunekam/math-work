# A half-integral point through row 4382

Let the membership coefficients be 1 on the full support, 1/2 on the nine indicated coordinates and 0 elsewhere. All 4,319 ordered sum rows from 64 to 4382 lie in the registered envelope. The reference is the exact H4382 Boolean donor. The certificate lists edits of its full support and separately lists the half coordinates. It certifies a fractional relaxation of the finite problem, and leaves the Boolean H4383 extension open.

To replay from this run directory with Python 3, run

```sh
python search/verify_half_integral.py search/intermediate/horizon-4382.json search/relaxations/horizon-4383-half-integral.json
```

The verifier uses integers both for direct ordered-pair enumeration and for a packed square. Both computations represent four times the rational row sum. They give 341 full coordinates, nine half coordinates, 360 lower bounds attained and 274 upper bounds attained.

Even freely rounding all nine half coordinates while fixing the full and zero coordinates cannot give a Boolean solution. Write X, Y and Z for the decisions to round 3821, 3834 and 3877 upward. At row 3843 the lower bound 14 forces X or Y. Row 4056 is at its upper bound 30 and forces Y down. Row 4115 is at its lower bound 16 and forces Y or Z. Row 4193 is at its upper bound 32 and precludes X and Z both going up. These four conditions contradict each other. The four participating rows are independently recomputed in the verifier.
