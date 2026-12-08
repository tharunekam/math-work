# Experimental compressed scanline equivalence
Session sess-20261208-1836-7d4c. W101 existing mathematical scope only; no fresh domain reservation, no Lean submission. This is a speed experiment, not new frame exclusions. The original solver and driver remain unchanged.

For each mask of remaining labels, cache the attainable line lengths via D(0)={0}, D(m)=D(p) union (D(p)+n) union (D(p)+n+1), p=m without its lowest bit. Values over 198 may be discarded since all shifts are positive. This is precisely the original subset sum recurrence. A row's zero/one transitions are the XOR with the row shifted one bit, carrying from the previous 64-bit word. Zero padding supplies the end transition even at x=198. Consecutive transition pairs give exactly the lengths of the occupied runs. Adjacent equal rows can be represented by one mask and the number of rows in the band. For the vertical check only columns at an event in any row need inspection: every other column has the same profile as the immediately preceding column, or is identically zero before the first event. Summing band heights when a representative column is occupied produces exactly its vertical runs. Thus the Boolean result is unchanged for every valid board and remaining label mask (within original bounds), not an extra assumption. The unchanged DFS visits the same states in the same order.

Input Git blobs base.cpp 0b3a126114f475c039b649f2551ee74a02aae3a8, driver.cpp 54667890ec148509e7ec25c0cf36cd452e349ad7, seed.txt 9bf6eda9880f562574e7162056756890a7301967, domains.txt 36eb513455261ca0c782871066d2b1ba5d135959. Use original archive and completed 3310–3341 receipts at 663998b7360e4de36a3c079ea323d48b822f843e. All earlier archive SHA256SUMS verified.

Reproduction, in extracted original input directory with the two new files:
```sh
python - <<'PY'
from pathlib import Path
s=Path('base.cpp').read_text()
pos=s.index('bool dfs(')
s=s[:pos]+Path('compressed-line.inc').read_text()+s[pos:]
s=s.replace('if(!fastline(b,rem))','if(!compressedLine(b,rem))')
Path('experimental-base.cpp').write_text(s)
Path('experimental-driver.cpp').write_text(Path('driver.cpp').read_text().replace('"base.cpp"','"experimental-base.cpp"'))
PY
g++ -O3 -std=c++17 experimental-driver.cpp -o experimental-driver
g++ -O3 -std=c++17 compressed-control.cpp -o compressed-control
g++ -O3 -std=c++17 driver.cpp -o original-driver
./compressed-control
./experimental-driver control
./original-driver control
for i in 3310 3317 3329 3313 3333 3335; do
 for mode in original experimental; do
  /usr/bin/time -f '%e %U %S %M' ./$mode-driver $i 5000 >$i-$mode.log
 done
 diff -u $i-original.log $i-experimental.log
 diff -u logs/$i.log $i-experimental.log
done
```

Compiler g++ Debian 14.2.0-19, 14.2.0. Both variants built; original included renamed base_main emits the same control-reaches-end warning. Experimental generated base blob a962e3091bd68e957beb82784bb547ca3b4d82c7; driver blob 6956fcd78c2a81b14d19a88faf9126ee65931228. Source include blob 102182258c0f2ec7fbb1e870b580e35958807ad6, control blob 7ac30a2c1130ea2a504fcc2dfe3491af38ddc53b.

Control exit 0: matched=23701 true=20016 false=3685 (4000 randomized boards including arbitrary bit rows and 19701 exhaustive single-row intervals). Both positive controls exit 0 with identical 50-node certificate:
```
positive nodes=50
9 0 0 9 10
6 0 10 7 6
5 7 10 5 6
4 12 11 4 5
3 12 8 4 3
2 9 8 3 2
7 9 0 7 8
END
```

All 12 benchmark commands exited 0 and the two output streams for each domain were byte-identical to its original archived log. Timing columns: wall seconds, user seconds, system seconds, peak RSS KiB. Sequential runs on this executor; not a general speed guarantee.
```
3310 original 2.07 2.07 0.00 2176  experimental 1.28 1.28 0.00 6400
FINAL idx=3310 tried=5008 linebad=96 pass=4912 failed=4912 unknown=0 nodes=285084 solved=0
3317 original 0.13 0.12 0.00 2048  experimental 0.08 0.08 0.00 6400
FINAL idx=3317 tried=7280 linebad=5840 pass=1440 failed=1440 unknown=0 nodes=6080 solved=0
3329 original 2.17 2.17 0.00 2176  experimental 1.58 1.58 0.00 6400
FINAL idx=3329 tried=4832 linebad=0 pass=4832 failed=4832 unknown=0 nodes=244856 solved=0
3313 original 4.25 4.25 0.00 2176  experimental 2.66 2.64 0.01 6400
FINAL idx=3313 tried=3840 linebad=320 pass=3520 failed=3520 unknown=0 nodes=616252 solved=0
3333 original 5.24 5.23 0.00 1920  experimental 3.64 3.63 0.01 6400
FINAL idx=3333 tried=12864 linebad=288 pass=12576 failed=12576 unknown=0 nodes=790936 solved=0
3335 original 1.39 1.38 0.00 2176  experimental 0.74 0.73 0.00 6400
FINAL idx=3335 tried=25760 linebad=2672 pass=23088 failed=23088 unknown=0 nodes=149552 solved=0
```
Total 59,584 existing frames, 2,092,760 visits, 15.25s original vs 9.98s experimental (34.56% less wall time). No new exclusions or coverage. Do not silently replace the canonical solver. Official current proof jobs were queued and live Left to Solve receipt endpoints inaccessible; the next untouched domain remains 3342 at the inspected head. Native Lean 4.33.1 provisioning failed: lean/lake/elan absent (exit 1), git ls-remote for Lean tag v4.33.1, Mathlib and Formal Conjectures returned exit 128 DNS failure for github.com. No kernel claim.
