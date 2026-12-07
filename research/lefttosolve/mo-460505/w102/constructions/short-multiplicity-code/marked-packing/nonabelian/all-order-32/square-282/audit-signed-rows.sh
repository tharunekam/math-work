#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$here/ExactSignedRows.lean" "$here/AuditSignedRows.lean" "$work/"
cd "$work"
lean --version
sha256sum ExactSignedRows.lean AuditSignedRows.lean
export LEAN_PATH=.
lean -j1 -o ExactSignedRows.olean ExactSignedRows.lean
lean -j1 AuditSignedRows.lean
