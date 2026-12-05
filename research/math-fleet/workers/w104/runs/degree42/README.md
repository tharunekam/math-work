# The degree-42 count is 25

The arithmetic census classifies all 57,802,864,896 Frobenius orbits of unit exponents modulo $2^{42}-1$. The 25 standard orbits remain. There are 2,427,720,325,632 unit exponents, and multiplication by 2 has orbit length 42 on every unit.

The complete degree-21 table checks 84,672 base orbits, of which 27 can extend. Further projections to degrees six and fourteen leave exactly 536,382 normalized candidates. Independent full-field evaluation verifies 536,337 six-input exclusions from the base and relative-trace-one searches. The other 45 candidates include all 25 standard orbits. Ten explicit difference-one certificates exclude the remaining 20 orbits through reciprocity. Every final certificate was checked by a separate carryless binary field implementation. This is a finite computational result.

The last reciprocal pair requires a different witness from the other nine. Its first normalized exponent is 733007751850. Twice that exponent is $(2^{42}-1)/3-1$, so its power map at a nonzero input is a cubic character divided by the input. On fixing the character values $A$ at $x$ and $C$ at $x+1$, the derivative with output $b$ reduces to the quadratic $b x^2+(b+A+C)x+A=0$. Testing the nine pairs of character values gives every nonboundary input for that output. For twisted output 395147637824 the full fiber has six members. Undoing the output squaring gives the original output 3573683060840. The accompanying CSV records three representatives and the checker independently evaluates both members of every pair.

[Replay driver](hosted.py) · [Subfield and streamed coverage](RESULT.json) · [Final candidate inventory](residual.tsv) · [Full-field certificates](final.csv) · [Cubic-character search](cubic-fiber.py)
