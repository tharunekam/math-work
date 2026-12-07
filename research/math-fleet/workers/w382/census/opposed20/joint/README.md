# Joint compatibility of 21- and 20-point halves

For a 20-point half with a given 22-site border, the first search indexes every 21-point half by its forced omissions. It lists exactly the 21-point words whose forbidden sites avoid that border. A second intersection tests the reverse constraint on each of these same words. Each surviving pair is then placed on its 90 physical sites. The program records an occupied four-term progression, including two sites on each side of the midpoint, or reports the first counterexample and returns a failure status.

For the first 65,536 borders, 6,355,676 facing words passed the first condition and 3,344,302 could satisfy the reverse condition with some partner. Checking the actual partners left 167,486 pairs. Every one contained a crossing progression. On three separately selected borders the independent checker tried all 23 remaining bits and tested progression starts directly on a 90-entry Boolean array. It reproduced all 532 joint pairs, all 29 step totals, and each witness checksum.

The search uses the eight population-21 chunks whose manifest is stored at `../../population21`. The counters describe this census. A Lean coverage theorem is still required to use them for the interval-wide bound.

```sh
python3 run_join.py ../../population21 checked 1587 1588 738947 738948 3266609 3266610
python3 check_join_sample.py ../../population21 checked
python3 run_join.py ../../population21 checked 0 65536 0 4194304
```
