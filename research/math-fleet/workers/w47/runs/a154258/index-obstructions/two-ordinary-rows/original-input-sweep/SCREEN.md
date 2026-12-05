# Direct search in the four-row obstruction progression

The progression is n=3109993802059079597369987 + k·5246726770511988169187010. Every member excludes ordinary Fibonacci indices below 8 by the four-row period proof. The search uses the exact original admissibility conditions; it visits ordinary indices from 2 upward, then squared indices in increasing order, and screens the remaining positive odd residuals.

Locally, the disjoint batches k=0,…,1,024,999 each returned a three-base probable-prime witness. This is a screening result. The hosted reproduction emits an exact witness record for each integer and independently reconstructs every sum in Python and checks every chosen prime with PARI isprime. Its exit status must be read before reporting that whole prefix as rigorously verified.

For two individual inputs the independently checkable integer certificates already prove exact least ordinary index 28. Their odd prime summands are respectively 250849116891980213448428000107 and 2553401393765018781436172050177 (squared indices 7 and 23). The complete lists have 799 and 833 proper compositeness divisors for the parity-compatible earlier residuals; the Fibonacci square at index 73 or 75 already exceeds the corresponding entire input. The recursive Pratt certificates can be checked solely by integer arithmetic.
