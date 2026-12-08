#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=.
exec 3>commands.log
export BASH_XTRACEFD=3
set -x
lean --version > version.log 2>&1
lean -j1 -DwarningAsError=true -o GlobalMod8Arithmetic.olean GlobalMod8Arithmetic.lean > compile.log 2>&1
leanchecker -v GlobalMod8Arithmetic > checker.log 2>&1
sha256sum GlobalMod8Arithmetic.lean GlobalMod8Arithmetic.olean > SHA256SUMS
