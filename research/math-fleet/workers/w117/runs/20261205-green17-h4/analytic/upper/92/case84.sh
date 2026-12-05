#!/usr/bin/env bash
set -eu -o pipefail
code=$1
work=$2
result=$3
shift 3
cd "$work"
export LEAN_PATH="$PWD"
python3 -I "$code/upper/92/shard_triple.py" "$@" --chunk 800 --budget 150 | tee "$result/generation.log"
cp module-order.txt quota-manifest.json "$result/"
archive_checked() {
  shopt -s nullglob
  files=( TripleCase*.lean TripleCase*.olean )
  if (( ${#files[@]} )); then tar -cf - "${files[@]}" | xz -1 -T2 > "$result/objects-and-sources.tar.xz"; fi
}
trap archive_checked EXIT
while IFS= read -r name; do
  /usr/bin/time -f 'elapsed=%e peak_kib=%M' lean -j1 -DElab.async=false -o "$name.olean" "$name.lean" 2>&1 | tee "$result/$name.log"
  sha256sum "$name.lean" "$name.olean" >> "$result/hashes.txt"
done < module-order.txt
