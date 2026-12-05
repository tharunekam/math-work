# A twenty-line obstruction with no single overflowing triangle

In this 512-line alternative filling for the 65-ray template, root direction 1 has a full pencil. Physical points 0, 1 and 2 all have complete point stars. All 383,306 triples of physical points generate at most thirteen points with the supplied lines. Nevertheless twenty of the lines already preclude extension to a full ambient space.

Starting with [0,3,17], ten lines force the thirteen points 0, 3, 4, 17, 18, 45, 46, 53, 54, 59, 60, 63, 64. Starting with [1,6,11], ten other lines force 1, 6, 11, 13, 17, 26, 27, 48, 53, 80, 83, 101, 123. Their only common points are 17 and 53. If the two initial triples lie in planes with at most thirteen points, these are the complete point sets of those planes. The line through 17 and 53 must have a third point in both, a contradiction.

`TwentyLines.lean` formalizes the entire concrete contradiction. It assumes that these two specific triples lie in line-closed planes of size at most thirteen, that a line completes the pair 17,53 with a different third point, and that the specified twenty lines hold. The proof uses natural-number point labels and makes no universal assumption about labels outside the finite ambient system. The kernel reported **no axioms** for `W247.TwentyLines.excludesTwenty`.

Official Lean 4.33.1 binary SHA-256 was `e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550`. The Lean source SHA-256 is `43541797bc5580b1e302cd38c152517188304caa8a0fdf2d9d4ce431b60935b3`. The command `lean -j1 TwentyLines.lean` exited zero, used 130,528 KiB peak resident memory and took 1.495 seconds.

Run `node verify.cjs` for the independent table check. The contradiction applies to any configuration containing these twenty rows, in particular this 512-line alternative. The bare eight sections on 65 directions remain a separate extension question.
