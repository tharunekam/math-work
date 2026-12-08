# W101: union-of-scanline-runs relaxation
Session sess-20261208-1935-6b73. Existing W101 scope, replay of six already completed domains only. No new reservation, physical exclusion, root solution or Lean verdict.

For any union of maximal free intervals on a row or column, a tiling induces a set of distinct remaining labels meeting that union. Each rectangle intersects a scanline in one contiguous interval, hence cannot meet two distinct free runs separated by occupied cells. Every selected run is exactly covered by those disjoint intersections of lengths n or n+1. Thus the union length must lie in D(rem), the original attainable subset length set. Testing all subset sums of the run lengths is a necessary condition, stronger than testing only each run or the full union. If U starts at {0}, adding a run of length l replaces U by U union (U+l), so U subset D(rem) tests every union without enumerating them individually. All lengths are at most 198. The compressed row/column band representation from the parent preserves all runs and lengths. No simultaneous compatibility of the witnesses for different unions is asserted.

Inputs Git blobs: base.cpp 0b3a126114f475c039b649f2551ee74a02aae3a8, driver.cpp 54667890ec148509e7ec25c0cf36cd452e349ad7, seed.txt 9bf6eda9880f562574e7162056756890a7301967, domains.txt 36eb513455261ca0c782871066d2b1ba5d135959, compressed-line.inc 102182258c0f2ec7fbb1e870b580e35958807ad6. Original inputs from completed 3310–3341 archive at 663998b7360e4de36a3c079ea323d48b822f843e and compressed experiment at 2c0d7cbd01a542934e8fcd3c6d669209d02d0018. Source blob union-subsets.inc 824ddbbca2b68b99a944491065be46f377bdce83, union-control.cpp 3761144abd3b066ec2e36b041d3bae80a0666b12, union-line.inc 7e1fb0e1b1ffe506ed6b215ffeff4bd01a9b52c1.

Reproduction after extracting original inputs and copying parent compressed-line.inc and these three files:
```sh
python - <<'PY'
from pathlib import Path
s=Path('base.cpp').read_text()
pos=s.index('bool dfs(')
s=s[:pos]+Path('compressed-line.inc').read_text()+s[pos:]
s=s.replace('if(!fastline(b,rem))','if(!compressedLine(b,rem))')
driver=Path('driver.cpp').read_text()
for name,addition,repl in [('experimental','', ''),('union','union-line.inc','if(!compressedLine(b,rem)||!unionLine(b,rem))'),('subsets','union-subsets.inc','if(!unionSubsetsLine(b,rem))')]:
    u=s
    if addition:
        p=u.index('bool dfs(')
        u=u[:p]+Path(addition).read_text()+u[p:]
        u=u.replace('if(!compressedLine(b,rem))',repl)
    Path(name+'-base.cpp').write_text(u)
    Path(name+'-driver.cpp').write_text(driver.replace('"base.cpp"','"'+name+'-base.cpp"'))
PY
for m in experimental union subsets; do g++ -O3 -std=c++17 "$m-driver.cpp" -o "$m-driver"; done
g++ -O3 -std=c++17 union-control.cpp -o union-control
./union-control
./subsets-driver control
for i in 3310 3317 3329 3313 3333 3335; do
 for m in experimental union subsets; do
  /usr/bin/time -f '%e %U %S %M' ./$m-driver "$i" 5000
 done
done
```

Independent ternary enumeration of label uses and integer-set run sums: comparisons=1000 positive_controls=500 pass=512 fail=488 strict_random=11 explicit_strict=1. The 500 positive controls are disjoint rectangles of the remaining labels, including empty inventories. The explicit strict case is two separated 2x2 blocks with label 2 only: each individual run length 2 is possible, but the union 4 is not. This is a logical separation example, not an area-matched packing instance. The standard 256-cell positive certificate reproduced byte-for-byte, 50 visits.

All 18 six-domain replays completed; the freshly rebuilt compressed baseline logs matched the prior archive. All three variants excluded the same 59,584 previously excluded frames with identical tried, linebad, pass, failed, unknown=0 and solved=0 counts. Visits and wall seconds:
```
domain   compressed     full-union       all-subsets
3310     285084 1.26    285044 1.32      284922 1.23
3317       6080 0.08      6080 0.08        6080 0.07
3329     244856 1.47    244824 1.41      244824 1.41
3313     616252 2.84    613662 2.75      612350 2.63
3333     790936 3.71    790752 3.53      790286 3.46
3335     149552 0.81    149552 0.80      149552 0.71
total   2092760 10.17  2089914 9.89     2088014 9.51
```
All-subsets saves 4746 visits (0.227%) relative to the compressed baseline. Wall timing is one sequential sample per domain per variant, not a statistically established speedup. No reason to replace the original solver yet. The stronger predicate may be valuable in other domains.

Lean/lake/elan absent (exit 1); pinned Lean v4.33.1, Mathlib and Formal Conjectures git ls-remote all exit 128 due to GitHub DNS failure at 19:39 UTC. No formal claim. Current W101 R2 signed receipt 64361 remains on original route, exact canonical parent absent at 82827f89b9083dbe1d92231f0cb0123291cdb62e. Prior registered H2 is unchanged and open. Live signed-priority endpoint inaccessible. The next frontier remains 3342 at the preceding committed checkpoint; no fresh domain run.
