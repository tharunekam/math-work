#!/bin/sh
set -eu
source_dir=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$source_dir/EighteenBounds.lean" "$source_dir/AuditEighteenBounds.lean" "$work/"
cd "$work"
export LEAN_PATH=.
lean --version
sha256sum EighteenBounds.lean AuditEighteenBounds.lean
lean -j1 -o EighteenBounds.olean EighteenBounds.lean
lean -j1 AuditEighteenBounds.lean
