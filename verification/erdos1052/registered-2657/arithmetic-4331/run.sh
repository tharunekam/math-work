#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=.
exec 3>commands.log
export BASH_XTRACEFD=3
set -x
lean --version > version.log 2>&1
lean -j1 -DwarningAsError=true -o Residual2657Numerals.olean Residual2657Numerals.lean > compile.log 2>&1
leanchecker -v Residual2657Numerals > checker.log 2>&1
sha256sum Residual2657Numerals.lean Residual2657Numerals.olean > SHA256SUMS
