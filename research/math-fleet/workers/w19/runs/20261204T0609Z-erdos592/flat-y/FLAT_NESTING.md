# Constant-second-profile nesting with a retained finish handoff

This note concerns the finite synchronous common-owner model in
`../frontier/MILESTONE.md`. It supplies an arbitrary-length construction under
explicit inequalities. It does not solve every uniform height-three profile,
realize an adaptive strategy, or establish an ordinal partition relation.

Write `X = (X[0], ..., X[m-1])`, with `m ≥ 1`, and let `Y` consist of `m-1`
copies of a positive height `h`. All three pairs have this common profile.

## 1. A finish-aware extension of S(q)

Suppose indices `q,p` satisfy

1. `0 ≤ q,p < m`;
2. `max X[:q] ≤ X[0]`;
3. `max X[1:] ≤ X[q]`;
4. `h ≤ X[p]`;
5. `max X[p+1:] ≤ h`.

Then a compatible schedule exists. The maximum of an empty sequence is zero.

The older S(q) construction uses the final B gap `X[m-1]` to hold its initial
AB-marked sequence. The extension permits any B gap `X[p]`; the remaining BC
suffix runs inside one pending AB interval after AC has completed. C's actual
finish handoff then releases the remaining AB suffix.

### Construction

Start with A's first AB and AC cuts shared. Run the BC prefix through B's cut
`p` and C's cut `p`. Make that C cut also its first AC cut. B then makes its
first AB cut, using a physical gap `X[p]` after its preceding BC cut. This
supplies the required host maximum before B's flat AB span begins.

For `q > 0`, alternate AB through A's cut `q`, which is also A's second AC cut.
All these A gaps lie inside AC's first gap. B's corresponding AB gaps are `h`;
at B's cut `q`, also make its next BC cut, closing the BC host interval. For
`q = 0`, B's first AB cut is already that next BC cut.

Complete the remaining AC cuts inside A's AB gap `q`, sharing A's final AC
cut with the next AB cut. AC is now terminal. AB permits B, and BC permits C.
Run the remaining BC suffix without further AB cuts. If AB still needs B
cuts, these B moves all lie in one open AB interval of required height `h`.
Every remaining BC gap is at most `h` by condition 5. Once BC is terminal, C
can finish. B closes its pending AB interval with a final physical gap `h`,
and the remaining AB suffix runs directly. If AB has already exhausted its
cuts, its second owner remains permitted and the same BC suffix is legal.

### Exact height verification

- A's initial AB prefix has maximum `X[0]`, using condition 2, so it realizes
  the first AC gap exactly. A's remaining AC gaps have maximum `X[q]`, using
  condition 3, so they realize the AB host gap exactly. In the `q = 0` case
  the entire AC copy lies in the first AB gap and has that same maximum.
- B's BC host interval begins with physical gap `X[p]`. Its subsequent AB
  gaps are `h ≤ X[p]`, so the host closes at exactly `X[p]`. Its BC suffix
  has all gaps at most `h`; the final AB mark supplies height `h`, giving the
  pending AB interval exactly its required maximum. No BC marked interval
  includes that final added `h` after the last BC mark.
- Every C gap after its first retained event is `h`. Both its marked
  subsequences therefore have exactly the constant profile `Y`.

The four pair-phase checks above apply to arbitrary finite lengths. The
constructor `finish_tail_schedule` in `flat_nesting.py` implements these
formulas without invoking a target schedule search.

## 2. Consequence: every two-valued X and constant Y

Suppose X uses at most two distinct positive heights `a ≤ M`.

If `a ≤ h ≤ M`, choose q to be the first occurrence of M and p the last.
Before q all entries equal a, and after p all entries equal a, so every
condition in Section 1 holds. Endpoint occurrences of M and a constant X
are included.

If `h < a`, the ordinary S(q) family applies: every X endpoint is at least
h, and the prefix before the first M is constant a. If `h > M`, the existing
Middle-Nest family applies at any maximum-X gap with an adjacent Y gap. The
case `m = 1`, where Y is empty and no adjacent Y gap exists, is directly S(0).

Thus arbitrary repetition and arbitrary length of a two-valued X cause no
obstruction when Y is constant. In particular this covers every X word over
`{1,3}` with `Y` constantly 2, including `(1,3,1)` which was not covered by
the original S/U/Middle families.

This conclusion does not establish a theorem for three-valued X. At height
three, with h=1, the original S/U conditions leave words beginning and ending
with 1, with a 2 before the first 3 and a 2 after the last 3. With h=2, the
new one-sided extension still leaves words beginning with 1 and containing
a 2 before the first 3; the other endpoint can be 1 or 2. No unproved dual
template or insertion closure is assumed.

## 3. A proposed proper-fragment normal form fails

It is tempting to require AC and BC to become terminal only after AB is
already terminal, eliminating an early finish by C. That restriction is
false even for uniform constant-Y data:

- `X=(2,1)`, `Y=(3)`;
- `X=(2,3,3,2,1)`, `Y=(1,1,1,1)`.

Both have unrestricted positive schedules, checked by reconstructing all
three pair traces and all six height profiles. An exhaustive all-gap
successor-closure check, with early-C boundary states treated as stops,
contains no fully terminal state in either example. The certificates have
respectively 247 states and 350 transitions, and 1,479 states and 1,899
transitions. Thus any successful schedule must use that finish handoff.

This refutes only the proposed normal form. It is not a counterexample to
the unrestricted finite model, to the constant-Y existence question, or to
the ordinal Ramsey problem. No Lean kernel certification of these two
finite certificates is claimed. Their compact files and checker are retained
with this note so the failed normal form is not silently reused.

## Verification

`python3 flat_nesting.py` directly constructs and independently checks 3,016
certificates satisfying Section 1 among 1,089 constant-Y profiles with two
through six X cuts and heights in `{1,2,3}`. The formulas cover 926 of those
profiles. These checks validate the implementation of the all-length
construction; they do not prove a missing universal case by enumeration.

`python3 proper_certificate.py` regenerates and checks both restricted
successor-closure certificates, enumerating every gap value. It also checks
the positive unrestricted certificates. The original all-gap transition
source hash is included in each certificate.
