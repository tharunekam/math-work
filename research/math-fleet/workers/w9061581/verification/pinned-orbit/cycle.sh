set -u
w=/tmp/fleet-dec7-pinned
export PATH="/tmp/w9061580/lean-4.33.1-linux/bin:$PATH"
cd /tmp/w9061580/formal || exit
libs=$(lake env printenv LEAN_PATH)
cd "$w/w9061581" || exit
export LEAN_PATH="$PWD:$libs"
lean --version
sha256sum SemiprimeBezout.lean FullCycle.lean CycleModFour.lean
lean -o FullCycle.olean FullCycle.lean && lean CycleModFour.lean
ret=$?
printf 'cycle mod four exit=%s\n' "$ret"
exit "$ret"