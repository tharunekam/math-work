#!/usr/bin/env bash
set -euo pipefail

# Arguments are the stock Lean installation, the destination build directory, and
# an optional stock-module setup manifest. The source is adjacent to this script.
pin=$1
out=$2
src_dir=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$out"
out=$(cd "$out" && pwd)
cp "$src_dir/OriginalSelectiveReplay.lean" "$out/OriginalSelectiveReplay.lean"
setup_args=()
if [[ $# -ge 3 ]]; then
  setup_args+=(--setup="$(realpath "$3")")
fi
cd "$out"
"$pin/bin/lean" -j1 -DwarningAsError=true "${setup_args[@]}" -o OriginalSelectiveReplay.olean \
  -c OriginalSelectiveReplay.c OriginalSelectiveReplay.lean
cat > SingleWorker.c <<'C'
#include <lean/lean.h>
void __wrap_lean_init_task_manager(void) { lean_init_task_manager_using(1); }
C
gcc -O1 -fPIC -pie -I"$pin/include" OriginalSelectiveReplay.c SingleWorker.c \
  -L"$pin/lib/lean" -Wl,-rpath,"$pin/lib/lean" -Wl,--wrap=lean_init_task_manager \
  -lleanshared -o replay-selective-batch
