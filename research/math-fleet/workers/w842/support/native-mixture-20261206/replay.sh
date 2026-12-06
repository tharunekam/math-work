#!/bin/sh
set -eu
cd "$(dirname "$0")"
test "$(git hash-object balanced-slots-mixture.mjs)" = 5a66b8f28875b2daee25e667990ba67e9558ffbc
test "$(git hash-object expected.json)" = 414d5259f2711e1afd9f6ca42ffeae3240e5ff93
node --version
/usr/bin/time -o replay.timing -f 'elapsed=%e user=%U system=%S maxrss=%M exit=%x' timeout 90 node balanced-slots-mixture.mjs > replay.stdout 2> replay.stderr
cmp expected.json replay.stdout
test ! -s replay.stderr
cat replay.timing
