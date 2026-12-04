# Near-saturating two-column echoes are excluded at every fixed lag

A subsequent source check identified an unconditional result in the
same pinned sponsor kit. `Rule30HorizontalVocabulary.BackwardBarrier.no_periodic_strip`
at line 1854 excludes every spatially periodic background on a finite
band beyond any fixed starting depth at every sufficiently late age.
The exact source blob is `b72ee86093018476cbdf3ba3ddc19368a849e991`.
It rules out the hypothesized echoes below for every fixed `p,C`, even
when a phase of the proposed background contains no inverse marker.

Fix an integer lag `p>0`. Suppose there are ages `t_i→∞`, one integer
`C`, and `n_i≥t_i+p−C` such that physical columns `0,1` agree between
ages `t_i+s` and `t_i+p+s` for every `0≤s<n_i`. This is an additional
two-column echo hypothesis. Eventual periodicity of the center alone
only supplies the column `0` half.

Freeze spatial coordinates at the earlier row's left edge by setting
`Y_i(j)=x(t_i,j−t_i)`. Pass to a pointwise convergent subsequence on
the integer line, with limit `Y`. Write `F` for the global Rule 30
step. Finite dependence and translation invariance give
`F^pY_i(j)=x(t_i+p,j−t_i)` and convergence to `F^pY(j)`. The fixed-pair
inverse theorem `ClockNearSquares.agree` at temporal offset zero gives
row equality at `−d` whenever `0≤d<n_i`. For every fixed `j>C−p`, use
`d=t_i−j`; the inequalities hold for all sufficiently large `i`. Thus

    F^pY(j) = Y(j) for all j ≥ b,  where b=C−p+1.

If each later row is independently recentered, the formula instead reads
`Q_0(j)=Q_p(j+p)`, where `Q_s(k)=lim_i x(t_i+s,k−t_i−s)`. Physical site
zero is the varying depth `t_i` in `Y_i`, outside every fixed local window.

Since `F^p` is permutive in its input `j−p`, the displayed right-ray
identity determines `Y(j−p)` from `Y(j−p+1),…,Y(j+p)`. Here `Y(j)`
itself, the right side of the identity, is among the known `2p` bits.
Adjacent blocks therefore obey one deterministic right-to-left map on
the `2^(2p)` possible words. Every length-`2p` state starting at depth
at least `b−p` lies on a cycle: it has antecedents arbitrarily far to
the right under this finite map, and the stable image of a finite map
is a union of cycles. The states on the ray belong to one cycle. Thus
`Y` is identical from depth `b−p` onward to a spatially periodic row `B`.
The rule and `B`'s spatial periodicity extend `F^pB=B` from a right
ray to the entire line.

Unbounded settled black diagonals of the actual singleton exclude an
all-white `B`. More precisely, if `L` is a spatial period of `B`,
infinitely many settled black depths share a residue `a` modulo `L`.
For each fixed `s≥0`, choose one such `j` beyond `b−p+2s+2`. The
finite cone of `F^sY(j−s)` lies wholly in the periodic tail, and for
all sufficiently large `i` the actual diagonal at `j` is black.
At depth `j−2` it is white by the local update of the settled black
line. It follows that `F^sB(a−s)=1` and `F^sB(a−s−2)=0` for every `s≥0`.

If every temporal phase of `B` contains `010`, each phase has such a
marker starting within the next `L` sites of every position. Each
phase also has a black bit in every `L` sites. Choose a fixed
nonnegative matching depth `D≥b−p` and `h≥ceil((D+L)/2)`. A fixed
block of length at least `L+(L+1)h` from depth `D` agrees in `Y` and
`B`, hence agrees in the actual row for all sufficiently large `i`.
The `p`-periodic orbit of `B`, translated to that row's spatial frame,
supplies `h` predecessor phases ending in `B`. The inverse-marker front
bound contradicts this block once `t_i≥h`. Thus the necessary periodic
background has a phase containing no spatial `010`.

Permanent moving black and white lines alone do occur in nonzero
periodic Rule 30 backgrounds. For an explicit 36-periodic word take
`B=101011010001110101001101100010111100` with its first index zero.
The cyclic one-step update is `101010011011000101111001010110100011`,
the original word rotated left by 13 places. The three residues
`0,12,24` are black and `34,10,22` are white. Therefore `F^sB(−s)=1`
and `F^sB(−s−2)=0` at all ages since the corresponding initial
residues are `12s` and `12s−2` modulo 36. Every phase contains `010`;
the inverse-marker bound excludes this specific background.

For the spatial-background argument, a weaker hypothesis than the
fixed-column echo is sufficient and equivalent to the limiting right
ray. With a fixed lower depth `d`, for every upper depth `W≥d` and
every time threshold there must be an actual later age with equality
at all physical sites `j−t`, `d≤j≤W`, at lag `p`. Diagonal subsequence
selection gives exactly a left-edge limit with `F^pY=Y` on that ray;
convergence to such a limit conversely gives all finite bands. The
unconditional periodic-strip exclusion rules out the quiet-band
hypothesis by `EdgePeriod.local_return_model`, line 1664 of the same
module. The finite composition appears in `SponsorAllLateBands.lean`.
Hence `t+p` minus the maximum length of a lag-`p` agreement at the
fixed pair `0,1` tends to infinity. It remains open whether a periodic
center would force an incompatible echo on the first eastern column.

The two-column inverse is `Rule30ClockNearSquares.agree`, line 158 of
the sponsor module at commit `9cf48d591785a51168f591c763de379ae7bb22b6`,
blob `8c2af927fc1688afc0c35716bdaf06ea4b6d8c16`. The finite-state
predecessor construction is the right-ray version of the sponsor kit's
`Rule30Equivalents.PeriodicPoints` proof for global periodic points.
The spatial marker estimate is recorded in `MARKER-FRONT-BOUND.md`.
This derivation is ordinary mathematics.
