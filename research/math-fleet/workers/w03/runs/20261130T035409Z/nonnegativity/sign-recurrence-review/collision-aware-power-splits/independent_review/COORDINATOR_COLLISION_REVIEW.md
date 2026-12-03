# Independent noncontributor review: collision-aware paired splits

## Verdict and attribution

**PASS for the complete ordinary statement and its exact nine-donor maximum.** The reviewer made no contribution to this packet before freeze. The collision formula, general sign criterion, injectivity, finite-family exhaustion, exact arithmetic, and limits of the conclusion were checked independently.

The frozen report is `COLLISION_AWARE_SPLIT_OBSTRUCTION.md`, 8,716 bytes, SHA256 `d68d676eab175b26871988a3470914dece26197be3484f27317aa7c5788070ab`, Git blob `f1aea1f93986cbe0bfd1394709487366d4444bf8`. Its manifest is `ad7afa71020bcd219e0c2ba761f458e30ce2fc1b5b0080552429562719d671ae`. The exact preceding fixed-excess source is `75f386ca801e965fff764314a29a01d60490639bb8924656c0a431d7725cba77`, independently approved in the adjacent packet.

Root's pre-freeze scalar calculation and the math agent's collision observation remain disclosed contributions. Root's later all-prime replay is useful distinct arithmetic evidence but is correctly labelled `PASS_SCOPED_NOT_SOLE_INDEPENDENT_WHOLE_APPROVAL`. This review supplies the separate noncontributor whole-packet gate. No frozen author or contributor files were edited.

## 1. Exact denominator with collisions

Every part of `nu=mu-{1}` is less than `p`, because its total is `q-p<p`. Consequently the source has a unique `p^2` and denominator `p^(s+1)*z_nu`. For a distinct chosen value `b`, let `eta=nu-{b}` and `m=m_b(nu)`. Then `z_nu=b*m*z_eta`.

In the donor, the new values `pa,p(p-a)` are distinct. Their only possible collisions are with retained copies of the same values, whose reduced multiplicities are `h_a` and `h_(p-a)`. Introducing one copy multiplies the corresponding factorial by `h+1`. The other two new parts, `ba,b(p-a)`, are not divisible by `p`: all factors are positive and less than the prime `p`. They are distinct and cannot collide with any retained or new `p` multiple.

Thus the exact denominator is

\[
z_\rho=p^s b^2a^2(p-a)^2z_\eta
(h_a+1)(h_{p-a}+1),
\]

giving precisely equation (3). This reasoning still applies if `b=a` or `b=p-a`; the multiplicities in `eta` are taken after removal of `b`, as required. Two positive collision counts would put parts summing to at least `p` inside `eta`, contradicting its total `q-p-b<p`.

Recovery works with duplicates. The two non-`p` parts determine `b` by their gcd and then determine the unordered split. The convention `a<p/2` picks its unique smaller member. Removing one occurrence of each new `p` multiple leaves exactly the retained multiset, even if extra identical copies remain. Restoring `1,b` recovers `mu`. Hence different source profiles, part values, and canonical parameters cannot claim the same donor. Repeated choices of an indistinguishable occurrence of the same `b` are not separate donors.

## 2. Necessary and sufficient sign parity

The donor has gcd one, so its actual and squarefree moments coincide. Prime two gains two incidences and keeps its sign and value. Prime `p` has `s` divisible parts, an even count, and contributes the same positive factor as the squarefree source.

For any other odd prime, independently counting the four added parts and one removed `pb` gives the author's two formulas for `j'`. The complete sign case distinction is:

| Original count / divisibility | Transition | Sign reversal |
| --- | --- | --- |
| `j=0` | `0->0` or `0->2` | No |
| `j=1`, prime divides `a(p-a)` | `1->3` | Yes, whether or not it divides `b` |
| `j=1`, prime does not divide `a(p-a)` | `1->1` or `1->2` | No |
| `j>=2`, prime divides `b` but not `a(p-a)` | `j->j+1` | Yes |
| All other `j>=2` cases | `j->j` or `j->j+2` | No |

The two reversal sets in (5) are disjoint by their count conditions. Since no local factor vanishes, multiplying their signs gives exactly `(-1)^f`. This is necessary and sufficient for the donor's sign relative to its source. An even number of local reversals is allowed; the earlier CRT construction merely makes the reversal set empty. There is no implicit exclusion of favorable donors in the finite obstruction.

## 3. Full-cutoff source and the nine ratios

For the prescribed source `p=7,q=13,mu=(1,1,2,3)`, the original moment is `1/(3*4)=1/12`. Removing one one gives `z_nu=6`, hence `beta=1/72` and `L=1/4608`.

The squarefree prime-seven factor is `(7+6^4)/8=1303/8`. Its additional square branch contributes `-6*7^3/8=-2058/8`. Therefore the source moments are `1303/96` and `-755/96`. The unlabelled denominator is `6*7^5=100842`, giving the exact source weights in equation (6). The prime-thirteen square branch vanishes. All other cutoff primes keep their prescribed normalization; their local factors here are one.

The only distinct values in `nu` are `1,2,3`, and the only canonical positive parameters are `1,2,3`. Thus the nine-row family is exhaustive. For `a=1,3`, the only odd-prime sign change is at three, and its moment ratio is `(−5/4)/(1/4)=−5`. For `a=2`, the new prime-five factor is `7/2`. At `b=3` the prime-three count additionally changes `1->2`, multiplying by seven; otherwise it stays fixed.

Combining these moment ratios with the independent collision calculation gives:

| `b,a` | Denominator ratio | Moment ratio | Contribution divided by squarefree source |
| --- | --- | --- | --- |
| `1,1` | `7/36` | `-5` | `-35/36` |
| `1,2` | `7/200` | `7/2` | `49/400` |
| `1,3` | `7/288` | `-5` | `-35/288` |
| `2,1` | `7/144` | `-5` | `-35/144` |
| `2,2` | `7/200` | `7/2` | `49/400` |
| `2,3` | `7/576` | `-5` | `-35/576` |
| `3,1` | `7/216` | `-5` | `-35/216` |
| `3,2` | `7/600` | `49/2` | `343/1200` |
| `3,3` | `7/432` | `-5` | `-35/432` |

All nine partitions in the source agree with these parameters and are distinct by recovery. In particular, the duplicated 14 in rows `(1,2)` and `(3,2)` requires the factor of two. Omitting it would incorrectly increase the payment.

The donor gcd is one in every case, so no surviving square branch is missing from these moment calculations. The source uses the actual modulus `91*Pi_91`, with both required squared primes `7,13`. This agrees with the author's literal Ramanujan-divisor implementation and root's separate closed prime-power implementation, which retain all 24 primes through 91.

## 4. Maximum, two deficits, and scope

Every donor is available once, and all nine weights are nonzero. Maximizing their subset sum therefore selects exactly the three positive rows. Their total ratio is `637/1200`. The exact numerator of the actual maximum is

\[
1303\cdot637-755\cdot1200=-75989.
\]

This proves

\[
w_{91}(\lambda)+\sum_{\text{positive donors}}w_{91}(\rho)
=-\frac{75989}{11616998400}<0.
\]

For the designated squarefree reservoir, subtracting `L` instead yields `-127439/11616998400`. The actual maximum exceeds that reservoir deficit by exactly `1/225792=L/49`, as required by the previously proved power-correction identity. This distinguishes the actual-source comparison from the stronger designated reservoir comparison.

The six negative ratios sum to `-105/64`. Adding all nine donors gives the stated `-10565081/46467993600`, strictly below the positive-subset maximum. No donor-selection alternative inside this complete family can repair the source.

The conclusion rules out a sourcewise theorem using only this paired-split family at every balanced pair. It does not rule out additional refinements, a transfer between sources, or the eventual fixed-excess allocation above its displayed threshold. It does not compute `e_91`, any complete logarithmic-order coefficient, or a complete marked-loss reservoir. These limits are stated correctly in the source.

## 5. Bound evidence and review independence

The manifest's exact source, checker, and result bytes and Git blobs were verified. Its input is the unchanged fixed-excess report. Root's scoped evidence is also bound:

| Artifact | SHA256 |
| --- | --- |
| `ROOT_SCOPED_NINE_DONOR_REVIEW.json` | `41f5563fb4bbdd421d1eae612f33897a5f8ecc3716f0120e953e2095b4eb17e6` |
| `ROOT_SCOPED_NINE_DONOR_REVIEW.md` | `e8bf430231e675e933ac0e8bc058073dca47970b71dbc636109a5332b559cbb4` |
| `ROOT_replay_nine_donors.py` | `faa5630a5020cb9b9978f2af8b92cbda185795f6ba52f63a150f6e3a94cc70d2` |
| `ROOT_NINE_DONOR_REPLAY.json` | `49df0fe87087d7707aa11c9e306fcef6a0c2c3473ea9a27745f606253903881c` |

The contributor scope of these root artifacts is preserved. The present approval rests on the independent general case analysis and explicit rational derivations above, together with exact binding of the separate arithmetic evidence. No duplicate coefficient search or native check was performed. No corrections are requested, and no full-sign, Lean, historical-novelty, or remote-publication claim is made by this review.
