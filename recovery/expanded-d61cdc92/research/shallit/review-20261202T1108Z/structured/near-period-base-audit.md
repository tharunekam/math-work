# Independent deficient-period finite-base certificate audit

## Result

**PASS.** The exact finite statement needed by the structured-filter proof is true:

> For every `16 <= q < 32`, every factor of the fixed point of `1->12, 2->23, 3->14, 4->32` of length `2q-5` having period `q` has `q=16`. Its first sixteen symbols are a cyclic rotation of `mu^4(2)=2314123212231423`.

At period sixteen there are exactly six accepted factors. Their roots are the rotations with offsets `0,1,2,3,4,5`. All other periods in the specified range have no accepted factors.

The complete even-start and odd-start length-four factor sets have nine and thirteen members, respectively, and are disjoint. This also verifies the parity separation used by the deficient-period descent.

This closes only the deficient-period finite-base dependency identified in the preceding structured-filter audit. It does not verify the separate joint-rank base, establish the unrestricted Hankel conjecture, or supply a Lean formalization.

## Scope and independence

The existing `near-period-base.py`, `near-period-base.log`, and its helper `factors.py` were read without execution or modification. The replay uses an independently written substitution routine and a fixed level-six factor enumeration. It imports no original project modules and uses only exact strings and integer indexing for the computation.

The replay range is exactly periods 16 through 31, factor lengths `27,29,...,57`. The additional length-four enumeration is the parity check explicitly required by the descent. No larger period search or joint-rank computation was performed.

Original source snapshots are retained under `source-snapshots/`. The portable replay command, from this directory, is:

```sh
python replay-near-period.py
```

Its principal artifacts are `near-period-replay.log`, `near-period-replay.json`, and `near-period-replay-summary.txt`.

## Proof of complete factor coverage

### Legal adjacent pairs

Starting with the known initial pair `12`, repeatedly collect the adjacent pairs in the substitution image of each known pair. Exact closure gives

`{12,14,21,22,23,31,32,41,42}`.

This closure supplies every adjacent pair in the fixed point: every later prefix is obtained by substituting an earlier prefix, and every pair of the substituted word is contained in the image of an adjacent pair of that earlier prefix. Conversely, starting with a genuine pair and taking pairs in its image only produces genuine factors, because the fixed point is unchanged by substitution.

The replay also verifies all nine pairs occur in `mu^5(1)`, at these zero-indexed positions:

| Pair | First witness position |
|---|---:|
| 12 | 0 |
| 14 | 6 |
| 21 | 23 |
| 22 | 1 |
| 23 | 2 |
| 31 | 5 |
| 32 | 3 |
| 41 | 11 |
| 42 | 7 |

### Two substituted blocks suffice

Every global starting index is uniquely `64t+j`, where `0<=j<64`. Since the fixed point equals its level-six substituted image, a factor of length at most 64 at that position is contained in

`mu^6(f(t) f(t+1))`,

starting at offset `j`. This is one of the nine enumerated length-128 blocks. For the largest factor length used here, 57, the largest endpoint is `63+57-1=119`, which is strictly below 128. Thus no required factor is truncated or omitted.

Conversely, each legal pair has a genuine occurrence. Substituting that occurrence six times realizes every enumerated factor in the fixed point. Therefore the union over all nine blocks and offsets `0,...,63` is exactly the full factor language at each required length; it includes no artificial factors.

For the length-four parity classification, the same coverage preserves starting parity: the global start `64t+j` has the same parity as `j`. The enumeration therefore proves completeness separately in each parity class.

### Audit of the original helper

The helper `factors(l)` uses `h=(l-1).bit_length()`, so `2^h >= l`, takes the same adjacent-pair closure, and scans all length-`l` windows in `mu^h(pair)`. This includes every offset `0,...,2^h-1`, because its maximum permitted offset is `2^(h+1)-l >= 2^h`. The same two-block argument establishes completeness. The extra offsets are genuine factors because the whole pair image occurs in the fixed point.

Thus the original helper's variable-level enumeration and the independent replay's fixed-level enumeration are both exact descriptions of the same language. Their resulting counts and accepted roots agree; the full replay log is byte-for-byte identical to the original log.

## Complete finite results

Each row starts with 576 candidate slots: nine legal pair images times sixty-four offsets. The table counts distinct factor words after deduplication.

| Period `q` | Length `2q-5` | Distinct factors | Accepted factors | Distinct accepted roots |
|---:|---:|---:|---:|---:|
| 16 | 27 | 182 | 6 | 6 |
| 17 | 29 | 196 | 0 | 0 |
| 18 | 31 | 210 | 0 | 0 |
| 19 | 33 | 224 | 0 | 0 |
| 20 | 35 | 238 | 0 | 0 |
| 21 | 37 | 252 | 0 | 0 |
| 22 | 39 | 266 | 0 | 0 |
| 23 | 41 | 280 | 0 | 0 |
| 24 | 43 | 294 | 0 | 0 |
| 25 | 45 | 308 | 0 | 0 |
| 26 | 47 | 322 | 0 | 0 |
| 27 | 49 | 336 | 0 | 0 |
| 28 | 51 | 350 | 0 | 0 |
| 29 | 53 | 364 | 0 | 0 |
| 30 | 55 | 378 | 0 | 0 |
| 31 | 57 | 392 | 0 | 0 |

The period test compares every demanded pair of positions: `w[j] == w[j+q]` for `0 <= j < len(w)-q`. In this range there are exactly `q-5` comparisons. There is no off-by-one loss.

The six accepted length-27 factors are listed below. All have occurrence witnesses within `mu^6(12)`, which occurs at the beginning of the fixed point; the witness offsets are therefore also actual global starting positions.

| Rotation offset of `mu^4(2)` | Root | Full accepted factor | Witness offset in `mu^6(12)` |
|---:|---|---|---:|
| 0 | `2314123212231423` | `231412321223142323141232122` | 16 |
| 1 | `3141232122314232` | `314123212231423231412321223` | 17 |
| 2 | `1412321223142323` | `141232122314232314123212231` | 18 |
| 3 | `4123212231423231` | `412321223142323141232122314` | 19 |
| 4 | `1232122314232314` | `123212231423231412321223142` | 20 |
| 5 | `2321223142323141` | `232122314232314123212231423` | 21 |

Checking only the maximal deficiency five is sufficient for the intended proof. A period-`q` factor of length `2q-epsilon` with `0<=epsilon<=5` has a prefix of length `2q-5` with the same period and the same initial length-`q` root. The verified assertion therefore applies to every allowed smaller deficiency as well. It does not assert that all six roots occur at every smaller deficiency.

## Complete parity-separated length-four factors

Even starts:

`1223 1232 1412 1423 2312 2314 2323 3212 3223`

Odd starts:

`2122 2231 2232 2321 2322 3122 3141 3142 3231 4122 4123 4231 4232`

The sets are disjoint. Thus an equality at an odd displacement cannot contain four consecutive compared symbols. In particular, the descent's exclusion of odd periods `q>=32`, whose equality length is at least `q-5>=27`, is justified.

## Source and output hashes

| Artifact | SHA-256 |
|---|---|
| Original `near-period-base.py` | `4db1a94b4e69312a6d41c1b7015eb36b548e3daa46be8000cc3b1f4d70ef7258` |
| Original `near-period-base.log` | `09fd9daa7226d25e9a320a1364a04d8c764ea51d6b6c5852513d3f5ff958eb3f` |
| Original `factors.py` | `6b20cc29597741cf453a43868b60ddef4d2d1487e510958ab894792a589d1f03` |
| Original `circulants.md` | `293509e88cdf2206b927c1d0f0b94e2522a90695214da53e5a9813729b7716c7` |
| Independent `replay-near-period.py` | `bf2794ecbd3f8203e5465cae5a34f77b3a0ca12471f354707ad4317b9bf708e0` |
| Independent `near-period-replay.log` | `09fd9daa7226d25e9a320a1364a04d8c764ea51d6b6c5852513d3f5ff958eb3f` |
| Independent `near-period-replay.json` | `5f698477898611c21138d317953533b497bbed36523dcd1b149d68bc030f9756` |

The original and independently generated logs have the same SHA-256 because every byte agrees, including the original formatting. The JSON also records the complete accepted words, rotation offsets, occurrence witnesses, and input/output hashes.

## Effect on the structured-filter audit

The updated `structured-filter-audit.md` promotes finite input P from an outstanding assumption to an independently verified input. The large-span joint theorem and overlap-freeness remain assumptions within that audit, and the scalar all-shift finite check through order 63 remains a separately owned dependency. No broader theorem is claimed here.
