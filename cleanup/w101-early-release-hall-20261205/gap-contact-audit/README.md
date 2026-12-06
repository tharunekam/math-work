# All-label justification of the fixed N52 gap-contact test

The 198-square initially contains 28 placed rectangles and four missing rectangles. A tile moved from a distant position can enter an untouched gap. This check includes every label allocated to this board.

Each connected component of the uncovered unit cells is determined by side adjacency. If every rectangle adjacent to a component stays fixed, any rectangle used to fill the component must lie wholly inside it. We enumerated every integral position and both admissible orientations for every available rectangle. A component can be covered only if its area is a subset sum of the areas of the distinct labels that fit.

| Gap area | Labels that fit anywhere inside | Area attainable |
|---:|---|---|
| 149 | 1, 4, 7 | No |
| 1047 | 1, 4, 7, 10, 11, 12, 13, 16, 19, 22 | No |
| 288 | 1, 4, 7 | No |
| 50 | 1, 4 | No |
| 84 | 1, 4, 7 | No |
| 290 | 1, 4, 7, 10, 11 | No |
| 24 | 1, 4 | No |

This establishes the gap-contact pruning condition used in the radius-eight and radius-nine search. The exact deletion-subset and kernel-independent geometric search counts remain as recorded in the original receipt.

The source coordinates were extracted from the fixed array in solver blob `9167a17020a8fb9cc125a9efaf8bb4410b08a6ad`. The four missing labels are 10, 13, 19, and 35. All seven components and their feasible label sets were computed twice using independent implementations. The contact minimum of three for these seven constraints was also reproduced by an independent subset dynamic program.

```sh
node analyze_gaps.cjs input.json reproduced.json
```

The complete search for repairs of radius at most nine uses the further component-area and geometric conditions recorded in the original receipt. These statements concern this fixed integer-cell packing.
