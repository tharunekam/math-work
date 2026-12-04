# The existing three-snapshot certificate cannot reach logarithmic-width samples

Source: `Rule30HorizontalDiversity.Returns.three_snapshots` in sponsor
PR533 at d710bc405f13f71947342bd827b9dd8111ed3a5d. The exact excerpt and
immutable source metadata are preserved beside this note. The source is
an open PR; this track has not rebuilt its toolchain or dependencies.

## Exact arithmetic limitation

The source compares the actual singleton rows at ages w+a, w+b and w+c.
Its hypotheses include a<b, b<c, 2b<=c, and 2(c-a)<=w+1, with all four
parameters natural. The first, third and fourth hypotheses alone imply

    a+1 <= b,
    2a+2 <= 2b <= c,
    c+2 <= 2c-2a <= w+1.

Therefore c+1<=w, and the latest compared age satisfies

    w+c+1 <= 2w.

The argument is valid over integers without any additional sign
assumptions. The other source hypotheses concern equality of actual
western windows; they cannot remove this necessary arithmetic limit.
The new standalone helper states precisely the three inequalities used.

The theorem therefore constrains a specific early-age sample. It cannot
be applied directly to control all collisions among ages below 2^k at
window width 4k once those ages extend past 8k. Combined with the
first-visit certificate's limit, this rules out using either existing
concrete early-age method alone as a uniform proof of the proposed
exponential-age multiplicity estimate. It is not an upper bound on the
actual vocabulary, and does not rule out other collision arguments.

## Collision route still open

The intended seed-specific bound is polynomial maximal multiplicity of
t -> W_(4k)(t) for 0<=t<2^k along unbounded k. This would imply growth
above the sponsor's 13/11 channel bound. The finite probe k=1,...,14 found
no collisions, but provides no uniform estimate.

The local return argument reconstructs common incoming words only when
the observed spatial window is at least twice the total compared time
span. That condition scales linearly in the time span. No justified
iteration currently converts it into a window of logarithmic width.

Generic finite-seed statements cannot be substituted without proof.
For example, a sufficiently long finite alternating block is stationary
on any prescribed inner window for a finite time, by finite propagation
and the fact that alternating rows are fixed by Rule30. This permits
arbitrarily many repeated short windows for other finite seeds. The
singleton's actual orbit must supply the missing restriction.

The independent claims_audit agent checked the arithmetic and its exact
source binding. In particular, c>a ensures that the source natural
subtraction c-a is the integer difference used in the helper. Lean
checking remains pending. No full-target proof, acceptance, or upstream
merge is claimed.

