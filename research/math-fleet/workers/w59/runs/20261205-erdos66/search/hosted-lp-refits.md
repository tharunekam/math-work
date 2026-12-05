# LP-guided refits and integer replay

The LP chooses an initial binary guess. For a cutoff C and a target T≤2C, each row from C through T−1 has only fixed–fixed and fixed–free pairs. Round the resulting linear row bounds to integers, solve their boxed relaxation, and round each free variable. Try nearest rounding first, then seeded random thresholds. The archived C++ weighted solver repairs the integer guess. All accepted rows are checked by direct pair enumeration and carry-free integer multiplication.

The four initial advances from H4377 were reproduced with Python 3.12, NumPy 2.3.5 and SciPy 1.17.0. The exact rounded guess changes in the receipt also permit replay without a numerical optimizer. From the search directory:

```sh
python3 -m pip install 'numpy==2.3.5' 'scipy==1.17.0'
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 replay_lp_refits.py \
  intermediate/horizon-4377.json lp-refit-path.json --verify-lp
```

For one 75-minute hosted run, reuse the existing computation and checkpoints checkouts, branch configuration, and SEARCH, BRANCH and RUNNER_TEMP variables. Run from the directory containing both checkouts.

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -u \
  "computation/$SEARCH/hosted_lp_refits.py" --budget 4500 --target 8192 \
  --seed 177198445 --jobs 2 --lp-seconds 4 --walk-seconds 5 --refresh-seconds 90
```

The driver refreshes the ten largest global donors every 90 seconds. For each strictly improved candidate it prints a JSON replay step with source and result hashes, both random seeds, the exact changes to the initial guess, and both the search and certified horizons. The existing publisher repeats both integer checks and compares the refreshed global record before committing. A run with no advance creates no commit. Allow 90 minutes of workflow time for dependency setup and final publishing.
