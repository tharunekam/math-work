# A periodic Rule 30 orbit realizing the gap-five gate

The gap-five gate in `PERIOD-TWO-RENORMALIZATION-AUDIT.md` extends
to an exact two-sided Rule 30 orbit. The center alternates with period
two. The orbit is spatially periodic and has no leftmost black cell.

Write `l_m(t)=x(t,−m)` and encode each 10-periodic temporal word as an
integer whose bit `t mod 10` is its value at `t`. Set `l_0=682` and
`l_1=1022`. Thus `l_0(2r)=0`, `l_0(2r+1)=1`, `l_1(2r+1)=1` and
`l_1(2r)=1−G(r)` for `G(r)=1` precisely when `r=0 mod 5`.
Let `S` denote cyclic right rotation of the ten bits by one position.
The inverse Rule 30 update across space is exactly

    T(a,b) = (b, S(b) xor (a or b)).

At 31 spatial steps the pair is `(682,767)=(S²(682),S²(1022))`.
The identity can be checked by this straight-line recurrence.

```python
def shift(value):
    return (value >> 1) | ((value & 1) << 9)

a, b = 682, 1022
for _ in range(31):
    a, b = b, shift(b) ^ (a | b)
assert (a, b) == (682, 767)
```

Since `T` commutes with `S`, after `5·31=155` steps the pair returns
exactly to `(682,1022)`. Continue the computed spatial words
periodically with period 155. The inverse identity at every depth then
rearranges to the ordinary forward Rule 30 identity at every spatial
site and every time modulo ten. In particular the update at the true
center forces `x(2r,1)=G(r)`. The two temporal words at western depths
17 and 18, read in increasing time, are `0101011110` and `0111100011`;
both are zero at time zero. This demonstrates that admitting the true
nonlinear eastern half still allows the gate counterexample when
spatially periodic configurations are in scope. Truncating the east
outside its finite domain of dependence preserves any given finite
gate prefix with the same initial western data.

The 31-step identity gives `l_(m+31)(t)=l_m(t+2)`. Thus the rows at
ages `t` and `t+2` differ by spatial translation. They are distinct
at every age: otherwise determinism would give exact temporal period
two thereafter, contrary to the period-five sampled eastern gate.
Their weights on a spatial period agree, so every period contains
both a white-to-black mismatch and a black-to-white mismatch. There
are arbitrarily many western lag-two discrepancies at every age,
despite the periodic center and the full Rule 30 inverse identities.
Temporal lag ten has no discrepancies in this orbit.

The same gate never enters the minimum-spacing-three class again
after a positive number of eight-column gate transforms. On five-bit
cyclic gate words, `R=S²(I+S²)` has kernel the constants and image of
even parity. The only even constant is zero. Thus the nonzero even
word `R(G)` remains nonzero and even under every later iterate. At
least two ones in five cyclic sites necessarily have a gap at most two.
