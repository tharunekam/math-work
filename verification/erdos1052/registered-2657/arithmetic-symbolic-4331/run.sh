#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=.
exec 3>commands.log
export BASH_XTRACEFD=3
set -x
lean --version > version.log 2>&1
lean -j1 -DwarningAsError=true -o Residual2657Symbolic.olean Residual2657Symbolic.lean > compile.log 2>&1
leanchecker -v Residual2657Symbolic > checker.log 2>&1
sha256sum Residual2657Symbolic.lean Residual2657Symbolic.olean > SHA256SUMS
