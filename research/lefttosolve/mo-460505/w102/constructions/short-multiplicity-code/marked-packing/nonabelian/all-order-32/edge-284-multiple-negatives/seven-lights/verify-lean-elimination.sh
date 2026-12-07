#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$here/LocalHostElimination.lean" "$here/AuditHostElimination.lean" "$work/"
cd "$work"
lean --version
sha256sum LocalHostElimination.lean AuditHostElimination.lean
export LEAN_PATH=.
lean -o LocalHostElimination.olean LocalHostElimination.lean
lean AuditHostElimination.lean
