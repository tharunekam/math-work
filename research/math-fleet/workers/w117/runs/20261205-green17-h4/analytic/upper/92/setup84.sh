#!/usr/bin/env bash
set -eu -o pipefail
code=$1
work=$2
result=$3
mkdir -p "$work" "$result"
cd "$work"
printf '%s\n' 'leanprover/lean4:v4.33.1' > lean-toolchain
lean --version | tee "$result/lean-version.txt"
printf '%s  %s\n' 708fc532f17e8b40c0e573e00524fb3caaa26b12a2b5f2418182670fb617cc58 "$code/upper/pair/ordinary-upper96-local.tar.xz" | sha256sum -c -
tar -xJf "$code/upper/pair/ordinary-upper96-local.tar.xz"
export LEAN_PATH="$PWD"
cp "$code/upper/92/"{Cuts92,Quota92,QuotaStep,Triple92,LiteralTriple}.lean .
for mod in Cuts92 Quota92 QuotaStep Triple92 LiteralTriple; do
  /usr/bin/time -f 'elapsed=%e peak_kib=%M' lean -j1 -DElab.async=false -o "$mod.olean" "$mod.lean" 2>&1 | tee "$result/$mod.log"
  sha256sum "$mod.lean" "$mod.olean" >> "$result/common-hashes.txt"
done
