# Fourth-neighbor transposition and high-denominator fifth searches

The first asymmetric-core search produced 966 marked five-label sets. Merging the completed cycle searches on all 94 and 872 sets with two independent three-column elliptic searches gave 120 distinct fourth-neighbor records. Transposing and comparing all of these against the previous 1,455 affine-square classes produced 42 additional classes. A further four-of-five search preserving two integral anchors and pooling square-equivalent observations produced five more classes. The resulting registry contains 1,502 marked five-label sets. Each new class has four exact common offsets. None yielded the fifth common offset required for a complete rectangle in the searches reported here.

The 42 normalized inputs are in `extra-asym-complete.seeds.json.gz`; the further five are in `extra-split-all.seeds.json.gz`. Both include original rational coordinates, anchor translations and square scalings. All four-by-five outputs were checked cell by cell. The search treats a chart as a choice of coordinates on a marked five-label set. Counts of charts can exceed counts of affine classes.

## Consecutive denominators

The 117 and 1,217 directly searchable charts from the original two bands were extended to every reduced root denominator through 100,000. Above the original graph bounds this checks 3,733,863,018 chart-candidate pairs. None added a fifth column. The original controls recover 468 and 4,868 known columns respectively.

Each of the 47 new classes has a five-label chart with two integral anchors. Every root denominator from 1 through 1,000,000 was tested on each chart. The controls recovered all 188 known columns. For the initial 32, the calculation was split at 10,000 and 100,000. The other 15 use a single band. All final square equations use exact integers; the GMP path handles large numerators. No two charts were combined by numerical approximation.

For finding additional *four*-cell neighbors, the native search retained the anchors and each pair of the other three labels. It scanned from 4,097 through 100,000 on both original bands, and from 1 through 100,000 on the initial 32 new charts. It then transported every exact extra row through the affine-square transformations to a common scale before taking unions. The merged set contains 150 distinct (marked class, matching four labels, extra row) observations. When two extra rows share four labels, the code also considers five-element selections omitting one of the previous rows. The independent five-by-five test is applied at each merge.

The ten outside-grid and Oleg four-cell rows were also transposed. Nine are among the prior 475. The remaining Oleg second orientation returns to class 1397. The tables in the evidence bundle retain the source files and exact rational rows.

## Squarefree denominators with many prime factors

For a chart \([0,D,s_1,s_2,s_3]\), prescribe an odd squarefree denominator \(q\). If \(D\equiv2\pmod4\), two squares with reduced roots of denominator \(q\) cannot have difference \(D\). Otherwise write \((D_0,h)=(D,2)\) for odd \(D\), and \((D/4,1)\) for \(4\mid D\). Split \(q=uv\) with \(u,v\) coprime, and require the smallest prime of \(q\) to divide \(u\). For every ordered pair \(ef=D_0\) with \(\gcd(f,u)=\gcd(e,v)=1\), test

$$
n=|fv^2-eu^2|/h, \qquad z=(n/q)^2.
$$

This exhausts all reduced candidates with \(z,z+D\) both squares. Indeed the two same-parity factors of \(Dq^2\) give this representation after dividing both by two in the even branch. A prime of \(q\) cannot divide both factors since the root numerator is a unit there. Fixing the side of the smallest prime removes the reversal. If \(D_0'\) is obtained by deleting every prime-power factor of \(D_0\) for primes dividing \(q\), the number of pairs per chart gap and denominator is precisely \(2^{\omega(q)-1}\tau(D_0')\). Python recomputed this count independently for every gap and verified the native totals.

The sieve tests the residues of \((f/r-er)/h\), where \(r=u/v\). A sieve prime dividing the denominator of a fixed label passes that label. Every modular survivor is tested using GMP integer square roots on all three remaining labels, including possible negative shifts. Four manufactured six-prime controls check the odd and divisible-by-four gap cases, overlaps between the gap and the denominator, negative labels and fixed-label denominators divisible by a sieve prime.

The prime pool is the 16 primes from 367 through 457 inclusive. On 1,334 original charts and the initial 32 new charts, all products of 6, 7 or 8 distinct primes of this pool were tested. All products of 9 to 12 of its first 12 primes were also tested. These disjoint campaigns give 74,298,433,536 chart-candidate pairs and 2,162,945 exact survivor tests.

On the initial 32 new charts, the search additionally tested products of 9 to 12 of the 16 primes containing at least one of the last four primes, then all products of 13 to 16 primes. For those 32 charts the resulting coverage is every product of at least six of the 16 primes: 58,651 denominators, with largest denominator 661,169,394,004,581,705,096,638,873,788,512,736,765,883. Neither campaign found a fifth. These are finite denominator families in the stated coordinates.

## Replay

`mixed-domain-evidence.tar.gz` contains all final native output streams, independent receipts and marked chart inputs. Its `mixed-index` directory preserves the exact fourth-hit projections from 966 cycle reports and both elliptic searches, together with their original SHA-256 digests. Regenerating the 42-class output from those compact inputs reproduced both marked seeds and receipt byte for byte.

Run from a repository root with Python 3.10+, a C++17 compiler and GMP development headers.

```sh
p=research/rational-fifth-row
d=research/square-additive/asymmetric-cores
mkdir -p replay
tar -xzf "$d/mixed-domain-evidence.tar.gz" -C replay
g++ -O3 -std=c++17 -DDIRECT_GMP "$d/asymmetric_direct.cpp" -lgmpxx -lgmp -o replay/direct
g++ -O3 -std=c++17 "$d/asymmetric_prime_support.cpp" -lgmpxx -lgmp -o replay/support
python "$p/asymmetric_support_controls.py" --bin replay/support --out replay/controls-result.json
python "$p/asymmetric_support_run.py" --bin replay/support --input replay/extra-asymmetric --output replay/check --support 6 8 --primes 367 373 379 383 389 397 401 409 419 421 431 433
python "$p/asymmetric_direct_run.py" --bin replay/direct --inputs replay/extra-split-all-delta --out replay/check-direct 1 1000000
```

Each raw-output digest is reproducible. Wall-clock times vary. The complete root statement remains open.
