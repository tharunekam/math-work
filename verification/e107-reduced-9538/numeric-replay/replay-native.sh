#!/usr/bin/env bash
# Reproduce the finite Boolean computation copied from the 53e0f187 H2 source.
# Usage: replay-native.sh EXACT_CANDIDATE.lean EMPTY_OUTPUT_DIRECTORY
set -euo pipefail
if [[ $# != 2 ]]; then
    echo 'Usage: replay-native.sh EXACT_CANDIDATE.lean EMPTY_OUTPUT_DIRECTORY' >&2
    exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
source_file=$(realpath "$1")
mkdir -p "$2"
output=$(realpath "$2")
if [[ -e "$output/E107FixedLeaves.lean" || -e "$output/E107FixedProbe.lean" ]]; then
    echo 'Choose a new output directory to preserve the previous receipt.' >&2
    exit 2
fi
lean=$(command -v "${LEAN_BIN:-lean}")
cc=$(command -v "${CC:-gcc}")
prefix=$("$lean" --print-prefix)
libdir=${LEAN_SHARED_DIR:-$prefix/lib/lean}
export LEAN_NUM_THREADS=1
python3 "$here/extract.py" "$source_file" "$output"
cp "$here/E107FixedProbe.lean" "$output/"
cd "$output"
export LEAN_PATH="$output${LEAN_PATH:+:$LEAN_PATH}"
"$lean" --version | tee toolchain.log
grep -Fq 'commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6,' toolchain.log
"$lean" -j1 -M768 -DwarningAsError=true -o E107FixedLeaves.olean E107FixedLeaves.lean
"$lean" -j1 -M768 -DwarningAsError=true -c E107FixedLeaves.c E107FixedLeaves.lean
"$lean" -j1 -M512 -DwarningAsError=true -c E107FixedProbe.c E107FixedProbe.lean
"$cc" -O1 -DNDEBUG -I"$prefix/include" -c E107FixedLeaves.c -o E107FixedLeaves.o
"$cc" -O1 -DNDEBUG -I"$prefix/include" E107FixedProbe.c E107FixedLeaves.o -L"$libdir" -Wl,-rpath,"$libdir" -lleanshared -o e107-probe
./e107-probe 0 990 | tee replay.log
grep -Fq 'all 990 passed: [0,990)' replay.log
sha256sum "$source_file" E107FixedLeaves.lean E107FixedProbe.lean E107FixedLeaves.olean E107FixedLeaves.c E107FixedProbe.c e107-probe replay.log > replay.sha256
