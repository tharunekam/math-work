# The long energy witness has an exactly coupled two-sided realization

Start a **finite, non-singleton** Rule30 row with center black, all
strictly eastern cells white, and western bit mask
1040339709325262448634734442822280035 (bit i at site -i-1). Evolve every
site by the ordinary unforced Rule30 rule. The center alternates from
ages 0 through 23 inclusive and first misses the pattern at age 24.
This uses no prescribed center or free exterior wall.

For every age 0 through 23 the actual west agrees with the white-wall
integer evolution used in the checked six-return obstruction. In
particular at age 8 it equals 256 times the starting west plus 195.
At ages 0, 2, 4 and 6 each actual row has at least six further full
alternating two-step returns: the latest return required is age 18.
Thus any claimed strict decrease of the same parity-weighted western
window energy at *every* such genuinely coupled finite-row transition
would give four strict decreases. The eight-bit prefix extension instead
makes the final energy at least its initial value.

This strengthens the method obstruction from an arbitrary or controlled
western row to a genuine full finite orbit. Only the initial row in this
example needs to have white east; the eastern cells subsequently evolve.
It does **not** place the witness in the orbit starting with only the
single black center. It does not exclude an energy theorem whose domain
is restricted by the actual single-seed origin. It does not prove Q01
or the fixed-center conjecture.

The companion checker computes the same 25 exact rows both as a set of
integer positions and as a packed integer in a moving left-edge frame.
The finite evolution is an exact mathematical certificate. The generic
western prefix/energy implication was kernel-checked in run 47296514943;
the additional two-sided finite replay has not yet been kernel-checked.
