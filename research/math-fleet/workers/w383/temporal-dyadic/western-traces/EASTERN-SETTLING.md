# Eastward settling and color counts in Rule 30

Write black as 1. The rule is L xor (C or R). Time windows are half-open. The statements below apply to every initial row on the integer line, including the distinguished singleton. They concern neighboring columns and leave the singleton center-density problem open.

## A sharp nine-step settling time

Whenever site z is black on rows a through a+8, row a+9 has white at z+1 and black at z+2. This pair persists as long as the boundary remains black. To verify the bound, index the next five eastern bits by the integer s with the nearest bit least significant, and append an arbitrary bit e at the far right. The new state is f(s,b,e) = (((s<<1)|b) xor (s|(s>>1)|(e<<4))) mod 32. The height array, in order 0 through 31, is

```
2 1 0 5 4 9 0 7 6 1 0 7 8 5 0 3 2 1 0 9 4 5 0 3 6 1 0 7 8 5 0 3
```

Height zero is precisely the pair 01 in spatial order. With b=1, both successors have height at most max(0,height−1). The maximum initial height is 9. There exists an actual right half avoiding the settled pair through time 8: use the ten-bit integer 1011. The cone for rows 0 through 8 ends at z+10. Condrey's all-one fiber permits any eastern initial row by placing an alternating tail to the west, so this witness occurs on a true orbit. Its finite cone also occurs from an initially finite row after truncation.

A permanently black boundary therefore forces its checkerboard to advance eastward at least two sites per nine rows by induction. A permanently white boundary has a stationary eastern white half if that half is empty; otherwise its nearest eastern black advances one site west per row until z+1 is black there permanently. The black-boundary result then applies from z+1. Condrey's Theorems 2 and 3 classify the required western completion for every such prescribed right half and prove that initial nearest-black motion for the white boundary. See https://arxiv.org/html/2609.09431v1 . This note makes no claim of literature priority for the nine-step bound.

## Earlier W383 population constraints and independent replay

Let B_z and W_z count black and white times in the same n rows. For all genuine orbits and all windows,

- B_(z+2) ≤ 6 B_z + 6.
- W_(z+2) ≤ 6 W_z + 7.

These two unconditional population inequalities are already proved in the worker’s weighted/TwoStepTransfer.lean and weighted/TwoStepBlack.lean. The white slope and offset were also established in weighted/TwoStepSharp.lean, using the prior 155-site cycle family recorded at https://wolframcollatzmahler.com/trove.html. The tables below are independent rechecks. The black driven-run witness gives its additive error with the specified right seed. The black inequality uses the next six eastern bits; the white inequality uses the next five. In either case let p(s) be its table below, c(s) indicate the requested color at z+2, and c(b) indicate it at the center. Every one-step input has c(s)+p(f(s,b,e)) ≤ 6 c(b)+p(s). Summation telescopes, with endpoint cost at most the table maximum.

Black potential, by the same nearest-bit convention (64 states):

```
4 1 6 1 2 0 6 3 6 2 4 5 2 0 2 4 4 3 3 1 2 0 2 4 4 4 6 3 6 0 2 2 4 1 5 1 2 0 4 5 4 2 4 3 4 0 2 2 4 3 3 1 2 0 2 4 2 4 6 3 6 0 2 2
```

White potential (32 states):

```
2 1 0 3 3 7 0 5 5 1 0 5 6 4 0 2 2 1 0 6 3 4 0 2 5 1 0 5 6 4 0 2
```

The black additive error 6 is attained by a constant white boundary and initial eastern word 58, with east-two trace 1101010101. The white additive error 7 is attained by a constant black boundary and initial eastern word 37, with trace 001000100. The compatible true western completion and finite truncation are as above. Thus neither additive error can be decreased by increasing the multiplier.

The white multiplier 6 is optimal even with an arbitrary constant error. An actual 155-site, temporal-period-10 traveling configuration has temporal words 89 and 873 at two consecutive sites, LSB first. Recursively reconstruct the preceding word from a pair (u,v) by rotating u one bit to read its next time and XORing with u OR v. After 155 pair steps the original pair returns; that identity verifies every spatial and temporal join. The site whose temporal word is 89 is white six times per period and the site two positions west has word 1015, white once per period. Repetition exhausts any fixed error when the multiplier is less than six. The sharp black multiplier is undetermined here.

The elementary potentials also give a measure-theoretic restriction. Under a temporally stationary probability law, if a particular site never flips almost surely, then the law is supported on the all-white configuration and the two spatial checkerboards. For a black boundary the western side is the forced checkerboard and each finite eastern prefix reaches it after finitely many rows. For a white boundary, the preceding classification gives either the all-white row or eventual local convergence to the appropriately phased checkerboard. Each fixed pair therefore ceases to differ from its limiting pair. Stationarity and bounded convergence imply probability one of already belonging to this three-point set. In particular the same conclusion holds for any empirical subsequential time-distribution of the singleton whose center flip frequency tends to zero. Determining the weights, or excluding such subsequences, requires additional information about the singleton.

## Verification

`check-eastern-boundary.mjs` enumerates true finite cones (with sufficient right bits), both potential tables for both boundary inputs and both far inputs, and the 155-by-10 temporal-word witness. `EasternBoundary.lean` supplies the all-orbit descent and the arbitrary-distance eastern checkerboard, while the earlier weighted modules supply the population bounds. Native status is controlled by the separate checker receipt.
