# The 36th primorial

The existing 449-site CRT witness gives $449\le Y(151)$. This directory checks the converse through obstructions to covering an interval of 450 sites. The complete 149 and 150 calculation is in the separate `finite149` directory.

Normalizing parity leaves 105 coarse and 1,155 fine profiles. The coarse transport census has 21 source classes. The fine census has 189. Every listed map sends source residual sites into the target interval and pulls back all 36 prime assignments. Each source tree splits on every residue at a chosen prime. A leaf supplies positive integer weights whose total exceeds the combined maximum capacities of all remaining primes.

Run the following from this directory. The numerical search proposes weights and the exact checker independently reprices them using integers.

```sh
python3 profile_plan.py . --verify
python3 -m venv .venv
.venv/bin/python -m pip install --only-binary=:all: numpy==2.1.3 scipy==1.14.1
mkdir -p results
cp seed/*.json results/
.venv/bin/python search.py plan-eleven.json results --parallel 3
python3 -I search.py plan-eleven.json results --check-only
python3 export_lean.py results generated
```

`checkpoint.json` records the checked seeds and their hashes. A successful source export produces declarations whose kernel verification is tracked separately.
