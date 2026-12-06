"""Keep the stock verdict separate. Reproduce its Lean invocation and record previously unavailable diagnostics."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

worker, canonical = (Path(s).resolve() for s in sys.argv[1:])
raw = (canonical/"tools/check.sh").read_bytes()
if hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() != "86418813a1ec40ac6f59c89920c7201c5788af1a":
    raise ValueError("unrecognized original stock checker")
stock = raw.decode()
expected = 'MSGS="$(timeout 1800 lake env lean --json ${OPTS[@]+"${OPTS[@]}"} "$SUB" 2>"$ERR")"; RC=$?'
if stock.count(expected)!=1:
    raise ValueError("original Lean invocation differs")
diagnostic = r'''measure_memory() {
  for metric in memory.peak memory.max memory.events; do
    if test -r "/sys/fs/cgroup/$metric"; then
      cat "/sys/fs/cgroup/$metric" > "/out/w402-$1-$metric"
    fi
  done
}
measure_memory before
MSGS="$(/usr/bin/time -v -o /out/w402-default-resource.txt timeout 1800 lake env lean --json ${OPTS[@]+"${OPTS[@]}"} "$SUB" 2>"$ERR")"; RC=$?
printf '%s\n' "$RC" > /out/w402-default-lean.exit
printf '%s' "$MSGS" > /out/w402-default-lean.jsonl
cp "$ERR" /out/w402-default-lean.stderr
measure_memory after-default
if test "$RC" != 0 && test -z "$MSGS" && ! test -s "$ERR"; then
  /usr/bin/time -v -o /out/w402-j1-resource.txt timeout 1800 lake env lean -j1 --json ${OPTS[@]+"${OPTS[@]}"} "$SUB" >/out/w402-j1-lean.jsonl 2>/out/w402-j1-lean.stderr
  printf '%s\n' "$?" > /out/w402-j1-lean.exit
  measure_memory after-j1
fi'''
(canonical/"tools/w402_profile_d4.sh").write_text(stock.replace(expected,diagnostic),"utf8")
runner=(worker/"checker/check_public_packet.sh").read_text("utf8")
command='bash /repo/tools/check.sh "$file" /out/verdict.json'
if runner.count(command)!=1:
    raise ValueError("current runner does not have the expected actual stock entrypoint")
profile=Path("w402-diagnostic-native.sh")
profile.write_text(runner.replace(command,'bash /repo/tools/w402_profile_d4.sh "$file" /out/verdict.json'),"utf8")
status=subprocess.run(["bash",str(profile)]).returncode
dest=Path("result/diagnostic")
dest.mkdir(exist_ok=True,parents=True)
out=Path(os.environ["RUNNER_TEMP"])/"w402-out"
for path in out.glob("w402-*"):
    if path.is_file():
        shutil.copyfile(path,dest/path.name)
record={"diagnostic_wrapper_exit":status,"stock_source_blob":"86418813a1ec40ac6f59c89920c7201c5788af1a",
        "original_job":146100863554,"interpretation":"Diagnostic reproduction; original canonical verdict remains separately archived."}
for f in sorted(dest.glob("*")):
    if "lean.jsonl" not in f.name and f.stat().st_size<15000:
        record[f.name]=f.read_text("utf8",errors="backslashreplace")
(dest/"observed.json").write_text(json.dumps(record,indent=2)+"\n","utf8")
print("W402_COMPACT_D4_DIAGNOSTIC "+json.dumps(record),flush=True)
if not (dest/"w402-default-lean.exit").is_file():
    raise SystemExit(1)
