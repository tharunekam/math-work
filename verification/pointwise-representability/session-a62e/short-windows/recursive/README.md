# Reproducing the 31-digit window

[Proof, scope and input conditions](../../../../../research/pointwise-representability/short-projected-windows/README.md) · [Totals](totals.json) · [Lean-verified 49-digit projection](../README.md)

The two implementations independently computed the prime orders, reduced moduli, group sizes, grid and interval bounds. They agreed on the lower and upper counts for the largest grid argument at every one of the 222 steps. The comparison does not require stored values for the other 128986 arguments. The code computes those afresh on each run. The [C++ trace](cpp-result.json) and [Python trace](vector-result.json) store each row as [prime, number of deleted classes, lower bound, upper bound]. The upper bound is specific to the padded class selection.

Use a C++17 compiler and Python 3.10 or later with NumPy. The final program uses only the Python standard library. All commands below were executed on the included sources.

```sh
g++ -O3 -Wall -Wextra -Werror -std=c++17 -ftrapv verify.cpp -o verify
./verify > cpp-result.json
python3 -I verify_grid.py > vector-result.json
python3 -I totals.py > totals.json
```

Both implementations use signed 64-bit integers for the recursion. The endpoint L is 4 · 10^16. The sum over any chosen residue classes is bounded by q times (floor(n/q)+1), at most L+q. The arithmetic in the interpolations remains within ±2L. All larger products in totals.py use arbitrary precision. Keep JSON integer fields exact when parsing these traces.

The comparison script reconstructs the 575 orders and 231 removed digits independently, checks the two traces, and evaluates both projection bounds and the t=1 wide counts. The original sieve's 735 seed guarantee and uniform interpretation are mathematical inputs. The procedure has no Lean verdict for the 31-digit result.
