# MO316208: no single-ended translated append transition of length at most 40, for any old or new endpoint

The original MO316208 remains unresolved. Its exact frozen statement hash is 5a6804f9fea29d0912b76be62cf5b75b6098d57eb7e1e5e494dbb4cd7f35c166, as recorded in checkpoint-0210 at c1ee66d6fcbc57441cb9c8cfd7f97b27e05177e1. It asks for a permutation of 1..n for every n>=8 with zero sum of adjacent reciprocal square differences. This new exclusion concerns a substantially narrower inductive construction. It is not a disproof of the original, a complete upper cap, or a Lean-checked result.

## Ownership and inputs

New run w09-20261205t0529z-append, operations generation 14, predecessor cc6975e4e3a91f591489d3454e8a5cd8cc2fdfbf, CORE-SCREEN.md. Legacy target and worker generation 17 expired at 2026-12-04T04:14:43Z; support task released. Guarded planner request commit 620b1355f494008c3059ab511f81f197efb1679e, workflow 47484224732. First attempt received 403 before push; after checking that the record was unchanged, reran once. The second attempt received 403 during post-push remote readback; the live registry nevertheless recorded this exact run at generation 14, lease until 2026-12-05T07:01:37.289510Z. Immutable readback 7df9e6540a63fd2772ec47934c662ead6dd2cd1e, registry revision 1597, blob 28bf99aca9e5a7482f988dedad8422763c18fe0a. Rechecked ownership at revision 1610 before checkpoint. No legacy control writes or overlapping native jobs.

## New finite mathematical theorem

For every integer 1<=m<=40 and every integer r>=0, there is no directed Hamiltonian path on {-r,1,...,m} starting at -r, ending at ANY vertex b in 1..m, whose translated reciprocal square difference sum vanishes identically in the translation variable. This rules out small single-ended neutral append transitions even if the endpoint offset changes between transitions. The previous extreme-endpoint theorem through m=48 remains intact; this new theorem is broader in endpoint freedom and shorter in width.

For a directed edge a->b write d=b-a and S=a+b. Its translated cost is -1/[d(2n+S)]. Distinct S give distinct simple poles, so a neutral translation identity is equivalent to sum 1/d=0 separately at every S. At a fixed S and absolute span |d| there is at most one unordered pair, and a path cannot use both directions of that pair (a 2-cycle). Distinct spans at that S have distinct tails and heads. Thus the exact nonempty neutral row catalogue at each S is sufficient to represent every candidate path, with no arity bound. A path supplies a directed degree cover with one omitted outgoing slot at its final vertex. Cycles in a degree cover are permitted for this necessary relaxation; therefore failure of this cover excludes all paths.

New exact pruning lemma: in a fixed-pole candidate domain, if one absolute span has uniquely maximal positive p-adic valuation for a prime p, it cannot appear in any neutral row using at most one orientation per span. Multiply the reciprocal sum by the LCM of all candidate spans and reduce modulo p: the term with maximal valuation is a unit, and all other terms vanish. Delete that span and repeat until stable. This pruning is exact, not a heuristic. For the tested domains the independent control with the pruning completely disabled produces exactly the same sorted row sets at all 37 maximum-width catalogues. All arithmetic in enumeration uses the exact LCM signed integer weights L/d, not floating point or modular hashes. The implemented span domain is bounded by 76; lcm(1..76)=410555180440430163438262940577600, and 76 times this is below 2^115, so signed 128-bit sums cannot overflow. At fixed pole the unordered pairs are disjoint, at most 23 for the actual max width 44; the two-bit masks per half are safe.

The C++ degree-cover implementation chooses an uncovered slot with the fewest compatible rows, branches exhaustively, and memoizes exhausted used-slot masks. A dummy one-slot row represents the omitted outgoing slot. Exactly one is permitted. All normal rows cover equal counts of tails and heads, so whether a dummy was selected is determined by the used mask; memoization is sound. The allowed dummy sinks are parity-compatible with -r: at odd S all d are odd, and reduction of the neutral reciprocal identity modulo 2 shows that the number of odd edges at each such S is even. Thus the path endpoints have the same parity.

A separate Python implementation includes a unique extra dummy token and **all** sink choices, without parity pruning. It independently checks each retained row with Fraction, checks distinct spans, pole, endpoint domain and uniqueness, and uses integer-bitset incidence intersections to exhaust each model. There is no cycle pruning or heuristic exclusion in either solver. Their visited-state counts differ because the Python implementation does not use the parity shortcut.

For 0<=r<=12 the width-44 catalogues are restricted to smaller m; for 13<=r<=36 the width-40 catalogues are restricted to smaller m. Restriction is exact because allowed tails and heads for smaller m are subsets, and row neutrality does not depend on m. Both pruned and unpruned enumerations agree in every maximum-width catalogue. All 814 pairs (m,r) with r<m<=40 and r<=36 exhaust. C++ visits 153644 nodes; independent Python visits 1337463 nodes. The remaining six pairs with 37<=r<m<=40 are excluded analytically: for the unique first edge -r->b we have S=b-r<=3; no internal positive-positive pair has S<3, and for S=3 the only available internal unordered pair is {1,2} of span 1. The first-edge span b+r>1 cannot be canceled by its single reciprocal. If r>=m, the first edge has S<=0 and no internal positive-positive pair at that pole, so no such neutral row exists, for any m. This covers every r>=0 and all 820 pairs with r<m<=40. This also excludes arbitrary compositions of only such short neutral single-ended transitions.

## Executed results and reproducibility

All 37 maximum-width catalogues contain 190413 row occurrences, of which 406977 occur in the 814 filtered model catalogues (not distinct globally). The exact C++ and Python source bytes are preserved in this directory. Compilers: g++ and Python3; GNU C++17. Run from the source directory:
```sh
g++ -O3 -std=c++17 flex.cpp -o flex
g++ -O3 -std=c++17 fcover.cpp -o fcover
sed 's/bool again=true;/bool again=false;/' flex.cpp > unpruned.cpp
g++ -O3 -std=c++17 unpruned.cpp -o unpruned
for r in $(seq 0 36); do
  if [ "$r" -le 12 ]; then W=44; else W=40; fi
  ./flex "$W" "$r" > "flex$W-$r.txt"
  ./unpruned "$W" "$r" > "raw$W-$r.txt"
  diff <(sort "flex$W-$r.txt") <(sort "raw$W-$r.txt") || exit 1
  for m in $(seq $((r+1)) 40); do
    ./fcover "$m" "$r" 10000 0 < "flex$W-$r.txt" | head -1
  done
done
python replay.py 40
python replay-all.py 40 $(seq 13 36)
```
The raw result and catalogue digests are in receipts.json. Equal-key sorting order may differ by compiler; compare exact row sets rather than order in that case. Exploratory replay at width up to44 reached limits in some larger cases and was interrupted; it is not used in the theorem. Neither a pinned Lean runtime nor a separately tasked reasoning agent was available. The Python replay is independent software verification, not an independent reasoning-agent review or Lean execution.

## Next research and publication

Do not repeat the fixed-endpoint or now any-endpoint single-ended neutral append searches for lengths <=40. The exact p-adic pruning can be used to remove impossible spans in all-arity Q pure high-high cap models, including the varying physical cores excluded only through arity eight in the previous checkpoint. This should be preferred over merely extending small append exclusions. A useful positive result still requires a physical cap, actual 48 Hamiltonian paths, prefix closure, unchanged full original official checker, and separate review. No such cap or original proof found this run.

Native run 47248901383 completed all three jobs; C90 and C94 returned UNKNOWN (1200.12 s, zero models) and long-Q TIMEOUT_NO_VERIFIED_CAP (2400.169 s, 9981 cases, 8 partial states, best 10 open slots). Exact archived artifact digests in receipts.json; do not restart those inputs unchanged. New support checkpoint 213400c2056fabe2ff3420fd40be131930b3365d preserves the scoped C90 all-67 theorem ExactTileC90All.noEligibleDegreeCover, Lean 4.33.1 and only propext, Quot.sound, not original acceptance. Existing MO121687 canonical acceptance remains recorded in the operations registry at merge 8126da9271f0e6aa5089621a7f04cd63d39fe755 and original proof digest f49fe489b9d03635db75f8e98af5fe661223df603a1762b13f830b0b28a9b4be. Existing MO503885 PR179759 open, unmerged, same head f403620bf1a20a99985b45b44eb518d46e63532a; mergeable=false at this readback, but no specific conflict diagnosis. Canonical file refresh for both received HTTP429; no new exact canonical byte check this run. No duplicate submissions, new original acceptance, or verified cash prize.
