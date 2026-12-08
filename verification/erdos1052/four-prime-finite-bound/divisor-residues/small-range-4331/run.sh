#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=.
exec 3>commands.log
export BASH_XTRACEFD=3
set -x
lean --version > version.log 2>&1
lean -j1 -DwarningAsError=true -o SmallCofactorArithmetic.olean SmallCofactorArithmetic.lean > compile.log 2>&1
leanchecker -v SmallCofactorArithmetic > checker.log 2>&1
sha256sum SmallCofactorArithmetic.lean SmallCofactorArithmetic.olean > SHA256SUMS
