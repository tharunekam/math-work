# Replaying the 4096-row integer extension

Run these commands from the archived worker `search` directory, with the two weighted solver sources beside `search.py`.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Werror weighted_frontier.cc -o weighted_frontier
python weighted_frontier.py replay intermediate/horizon-3968.json replay-4096.json --binary ./weighted_frontier --seconds 90
```

The verified input SHA256 is `98c7334d2292dc002d961ca4372147b3bd595bb631f61b76e06413045eae8145`. The seven successful targets are 3984, 4000, 4016, 4032, 4056, 4080 and 4096, with successive MT19937 seeds 261226 through 261232. Their fixed-below cutoffs are 3118, 3514, 2900, 3446, 3182, 3586 and 2980. The replay reproduced all seven candidates and the exact final 327-element certificate SHA256 `73e964401d5f538d66579eb13405cc7601a148f716ebdec7e6210cb276dbe31c`. `search.verify` independently recomputes the ordered integer counts at every row from 64 to 4095.

For target `T` the solver fixes precisely the bits below its cutoff `C`, with `2C≥T`. Every other bit from `C` through `T−1` can flip, including bits set to zero or one by a previous rational relaxation. On rows `C≤n<T`, the count is the contribution of the fixed low pairs plus twice the number of selected free bits `j` with `n−j` in the low prefix. Two free summands cannot contribute. The solver uses these integer row bounds, selects a violated row and scores sign-compatible flips on all neighboring rows. It increases weights when scores stop improving, uses short tabu tenures and restarts. Each emitted candidate goes through the independent checker; a search timeout establishes no infeasibility.

For example, this continuation keeps the original positions below 2048 and can refit the later positions of the H4096 seed. The output is a separate checkpoint that subsequent runs can resume.

```sh
python weighted_frontier.py extend replay-4096.json continuation.json --binary ./weighted_frontier --target 8192 --fixed-below 2048 --seed 7123 --seconds 8 --budget 300
```
