"""Run the original pinned kernel against 49 compressed color certificates."""
import hashlib
import json
import pathlib
import subprocess
import sys

lean = sys.argv[1]
root = pathlib.Path.cwd()
path = pathlib.Path("research/math-fleet/workers/w9061618/research/E19Packed.lean")
out = pathlib.Path("evidence")
out.mkdir(exist_ok=True)
source = subprocess.check_output(["git","show","HEAD:"+path.as_posix()])
assert path.read_bytes() == source
head = subprocess.check_output(["git","rev-parse","HEAD"]).decode().strip()
cmd = [lean,"-DwarningAsError=true","-DElab.async=false","--json",str(path)]
done = subprocess.run(cmd,capture_output=True)
(out/"command.txt").write_text(subprocess.list2cmdline(cmd)+"\n")
(out/"stdout.txt").write_bytes(done.stdout)
(out/"stderr.txt").write_bytes(done.stderr)
(out/"exit.txt").write_text(str(done.returncode)+"\n")
sys.stdout.buffer.write(done.stdout+done.stderr)
done.check_returncode()
audits = [json.loads(line)["data"] for line in done.stdout.splitlines() if line.strip()]
assert len(audits)==1 and "'E19Packed.sixSeven_checked'" in audits[0]
assert "does not depend on any axioms" in audits[0] or "depends on axioms: [propext]" in audits[0], audits
(out/"receipt.json").write_text(json.dumps({"commit":head,"source_sha256":hashlib.sha256(source).hexdigest(),"audits":audits,"original_tables":"W9061632 e88b3892fcaa1b687c082dc8b39ad8e7be50b42f","cases":49},indent=2))
