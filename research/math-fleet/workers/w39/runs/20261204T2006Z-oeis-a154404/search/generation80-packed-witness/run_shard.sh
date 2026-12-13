#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
i=$1
lo=$((50014784921601+i*16777216))
f="s${i}.bin"
./witness "$lo" 16777216 "$f" > "s${i}.log"
./verifier "$lo" 16777216 "$f" >> "s${i}.log"
sha256sum "$f" >> "s${i}.log"
rm "$f"
