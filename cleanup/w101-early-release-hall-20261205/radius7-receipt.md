# Fixed N52 radius-seven exact repair exclusion, 2026-12-06 UTC

Scope: keep the 102-square and the original allocation fixed; move exactly seven of the 28 placed oblongs in the 198-square and insert missing labels 10,13,19,35. This is an integer-cell computational exclusion, not a Lean theorem or global exclusion of N52.

Source b5be6054e75e152000e157f683f6b195a4fe5a92, Git blob 4562700964ce761577b5a395394af516028a2af1, SHA256 f24ba6ecfe2cc132eb34673e8240a12ce4dcc1cf3554f148dedf756aeca29bbd. The remote blob matches the executed local source. Commands: g++ -O3 -std=c++17 radius7.cpp -o radius7; ./radius7 6; ./radius7 7. Both completed normally.

```
radius=6 all=376740 hit=25278 area=2833 nodes=288260 success=0
radius=7 all=1184040 hit=159435 area=25750 nodes=23008058 success=0
```

The radius-six control reproduces all prior subset, gap-contact and area counts with a different final enumeration (no placement-coverage prefilter). Each original connected gap has no area equal to a subset of the four missing pieces; hence any successful repair must remove at least one adjacent original tile for each gap. Every free connected component must be assigned a disjoint subset of available tile areas. The recursive search then covers the first free cell in lexicographic (row,column) order. Any rectangle containing that cell must have its upper-left cell there, otherwise an earlier cell is occupied or outside the free set. Both orientations of every unused label are attempted. Thus exhaustive DFS is complete for this fixed integer-cell repair model. Precomputed region bitboards accelerate construction of the free-cell mask without affecting semantics.

Prior radii 0–6 excluded by 7079b0e5682b49439c7a4f2d50b3f206dd6acb4e and 7e411b1f71a5c65e06e432494d75fb40f99f5e0f. Together, 1,683,218 deletion subsets of sizes 0 through 7 excluded. No full tiling or canonical proof claimed. Radius 8 not run.
