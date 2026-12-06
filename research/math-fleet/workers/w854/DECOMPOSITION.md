# Four-slope forward lower bound

The registered statement at blob 3587af24ceed961c4b95d19f214bbf089f3fa1bb uses the strict prime-count function, 850 iterations starting from 1, and slopes 16 through 19. The four target bounds are 1,868,322; 5,439,831; 13,035,617; and 30,841,311.

For each slope, produce an explicit monotonically certified lower trajectory. Each transition reduces to a lower bound on the strict prime count at the parent’s linear argument. The verified count convention is `Nat.primeCounting_sub_one`. Shared finite sieve certificates will prove these prefix bounds. The Lean helper `certified` allows a trajectory shorter than 850 to be padded by the forward map's inflationary property. The final proof will instantiate all four slopes by finite case analysis and must pass the upstream stock checker.

The parent’s reduction and the counterexample retain their authors’ attribution in the claim and source. The native stock result is pending.
