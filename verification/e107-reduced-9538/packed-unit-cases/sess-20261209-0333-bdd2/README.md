# Checking the 101 direct resolution certificates

This replay checks the original 101 finite cases from W9061629’s reduced Erdős 107 certificate, using the packed-row proof from the earlier swarm session. It builds the original clause and resolution definitions, checks each sample’s exact word and list of parent references, and joins those results to establish the original `all_checked` and `no_interpretation` statements. The final step retains the earlier authors’ model argument.

The input is pinned to math-work commit `5fefbeb63f7ea739a4251fd308abdab91d36c05b`. The two input hashes are checked before source generation. Each compiled Lean module is replayed by the stock native kernel checker. The execution creates `split-receipt.json` with the source hash, object hash, command, process exit and output for every module.

Use Linux Lean 4.33.1, release commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Run the following from this verification directory in a math-work checkout, with the release binaries on the path.

```bash
set -euo pipefail
packet=$(pwd)
research=$(git rev-parse --show-toplevel)
output=$(mktemp -d)
revision=5fefbeb63f7ea739a4251fd308abdab91d36c05b
sources=verification/e107-reduced-9538/packed-unit-cases
cd "$output"
for module in CoreTraceAndFleet PackedUnitCases; do
  git -C "$research" show "$revision:$sources/$module.lean" > "$module.lean"
done
export LEAN_PATH="$PWD"
export LEAN_NUM_THREADS=1
python3 "$packet/split.py"
python3 "$packet/replay-split.py"
```

The 9,538 clauses in the original selected database have one fixed ordering in this argument. The theorem checks the specified 101 direct resolution chains. The full-file checker also has to verify the remaining 889 cases and connect the certificate to the registered geometric statement.
