set -u
cd /tmp/w9061580/formal || exit
export PATH="/tmp/w9061580/lean-4.33.1-linux/bin:$PATH"
for f in SemiprimeBezout FullCycle; do
 src="/tmp/fleet-dec7-pinned/w9061581/$f.lean"
 sha256sum "$src"
 lake env lean "$src" >/tmp/fleet-dec7-pinned/"$f".log 2>&1
 ret=$?
 printf 'compiler %s exit=%s\n' "$f" "$ret"
 cat /tmp/fleet-dec7-pinned/"$f".log
done