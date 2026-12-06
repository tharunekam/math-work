# Seven complete parallel classes with two disjoint exterior Steiner planes

The 93 six-point blocks on 66 directions contain seven parallel classes. Each class partitions all 66 directions into eleven blocks. All 77 class blocks are distinct. The same 13-direction section meets every block in zero, one or three points; its 26 three-secants form a Steiner triple system on the section. Eighteen of the secants belong to the seven classes. Eight further secants supply the other lines of the section. Eight remaining compatible blocks bring the total to 93.

In the physical realization each class partitions the 132 nonroot points into the eleven punctured rooted Steiner planes belonging to that class. All seven partitions coexist with the same two disjoint exterior Steiner planes. The two signed exterior copies have all their lines in the included rooted planes. Every one of the 95 specified planes passes its 260 generating-triangle and 260 parallel-count checks. The 1,926 distinct physical triples cover 5,778 point pairs. A separate whole-table census enumerates all 383,306 triples and finds exactly 95 closed Steiner planes, with exactly two avoiding the root.

The [six-class construction](../six-classes/README.md) has 100 rooted planes. This seven-class witness has 93. Completion of the local direction design requires 143 blocks; a full resolution would consist of thirteen classes. The global existence problem remains open.

Run the following commands from this directory.

```sh
node verify.cjs
node ../../two-planes-133/physical/materialize.mjs witness.json physical-lines.txt
node inventory.cjs physical-lines.txt
```

The checked returns are in [direction-receipt.json](direction-receipt.json), [physical-receipt.json](physical-receipt.json) and [inventory-receipt.json](inventory-receipt.json). The full direction witness always determines the rooted multiplication tables using the same deterministic materialization as the earlier examples.
