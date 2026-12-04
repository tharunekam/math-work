# Full-unit room for the cyclic signed-mask construction

This is an independent strengthening of `uniform-quarter.frozen.md`. It is a
paper proof, not a Lean theorem and not a solution of MO 489584.

Let `u` have bit length `l`, let `U = 2^l`, and let `q` be the number of zero
digits among those `l` positions. Choose any cyclic interval `I` of length `q`.
Let `J` be its complement. Form the positive and negative integers `P,N` by
keeping the one digits in `I`, negating the zero digits in `J`, and adding
`2^(b+1) - 2^a` for each ordinary component `[a,b]` of `J`, exactly as in the
cyclic construction. Then

    P - N = u,    N <= u,    P <= 2u.

The new inequality does not require that `I` minimize the number of one digits.
That minimizing choice is still used for the quarter-height bound.

If `q=0`, the whole word consists of ones and the construction is `P=U,N=1`.
Thus `N<=u`.

If `J` has one ordinary component `[a,b]` below the top position, its negative
part is at most the sum of all its positions plus `2^a`, hence at most
`2^(b+1)<=U/2<=u`. If that component ends at the top position, the top digit is
one and contributes no negative digit. Thus its zero digits sum to at most
`U/2-2^a`, and again `N<=U/2<=u` after adding the endpoint `2^a`.

The remaining case has two components of `J`, so `I=[a,b]` is an ordinary
interior interval with `a>=1` and `b<=l-2`. Write `w` for the sum of the one
digits in `I`. The positive integer is exactly

    P = U + 2^a + w.

If `w>0`, then `w>=2^a`, while the top bit and the bits of `I` give
`u>=U/2+w`. Consequently `P<=U+2w<=2u`.

If `w=0`, `I` contains `q` zeroes and hence contains every zero in the word.
All positions in `J` are ones. In particular the top bit and the `a` bottom
bits give `u>=U/2+(2^a-1)`. Since `a>=1`,

    P = U+2^a <= U+2(2^a-1) <= 2u.

This covers every case. Carrying within a positive or negative mask preserves
its integer value, so the inequality also holds after ordinary normalization.

For the coin-system application, let `A=B+uQ`. The comparison target is
`T=A+NQ`, and therefore

    T <= A+uQ = 2A-B.

Every failed prefix starts no later than `T`. Thus the quarter-height ray from
the earlier construction has **at least one full unit B of room** before `2A`,
improving the earlier bound of `B/2`. A corridor requiring strictly less than B
can use this margin even when equality occurs. The actual ray's step and
normalized dimension still require attention; this improvement does not close
the missing all-height corridor argument.
