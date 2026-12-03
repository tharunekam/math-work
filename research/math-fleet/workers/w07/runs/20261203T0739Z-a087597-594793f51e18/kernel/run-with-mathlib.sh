#!/usr/bin/env bash
set -eu
runtime_base="$(cd "$(dirname "$0")" && pwd)"
export PATH="$runtime_base/runtime/bin:$PATH"
export TMPDIR="$runtime_base/tmp"
export MATHLIB_CACHE_DIR="$runtime_base/cache"
cd "$runtime_base/mathlib"
exec "$@"
