"""Check the repaired H4 on a two-file clean tree with its accepted exact R2 prerequisite."""
from hashlib import sha1, sha256
from pathlib import Path
from urllib.request import Request, urlopen
import base64
import json
import os
import platform
import runpy
import sys
import subprocess
import time

root = Path.cwd()
area = Path(__file__).resolve().parent
result = root / "result"
result.mkdir(exist_ok=True)
formal = root / "formal"
canonical = root / "canonical"
source = "proofs/Erdos687.erdos_687.parts.iii.R3.H1.R1.H1.R2.H4.lean"


def save(name, value):
    (result / name).write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()


assert platform.system() == "Darwin" and platform.machine() == "arm64"
assert git(formal, "rev-parse", "HEAD") == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
runpy.run_path(str(area / "fork_check.py"))
parent = git(canonical, "rev-parse", "HEAD")
assert parent == "c4d7657dd68756f54901d321e0d3096f5e29885e"
candidate = root / "harness" / "research/math-fleet/workers/w843/research/stock-explicit-endpoint/H4.lean"
raw = candidate.read_bytes()
assert len(raw) == 402761
assert sha256(raw).hexdigest() == "526e38a3266fa5253bfdbc117401cb16ec8ae1d547143d37415ee58dd6722681"
blob = sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
assert blob == "32548b70f6d43840966d134c91b5f1ae5d2d7e27"
assert git(canonical, "status", "--porcelain") == ""
target = canonical / source
target.parent.mkdir(exist_ok=True)
assert not target.exists()
target.write_bytes(raw)
git(canonical, "add", "--sparse", "--", source)
git(canonical, "-c", "user.name=W843 clean verifier", "-c",
    "user.email=w843-check@users.noreply.github.com", "commit", "-m",
    "Verify the exact repaired five-eighths H4 on its accepted prerequisite")
assert git(canonical, "rev-parse", "HEAD^") == parent
assert git(canonical, "rev-parse", "HEAD:" + source) == blob
assert git(canonical, "diff", "--name-status", parent, "HEAD") == "A\t" + source
assert git(canonical, "status", "--porcelain") == ""
for name, identity in {
    "tools/check.sh":"6098833f653126b3398d5827a352e3c171291b22",
    "tools/lint.py":"1de1860775096b64aa201a05483e73a5b8309d61",
    "reductions/Erdos687.erdos_687.parts.iii.R3.lean":"f4a910c71de93d91c9e57afcedd98fec9236aa67",
    "reductions/Erdos687.erdos_687.parts.iii.R3.H1.R1.lean":"3ad861c296e3426a8c942e8afb679f5a3dd6c247",
    "reductions/Erdos687.erdos_687.parts.iii.R3.H1.R1.H1.R2.lean":"6ccecd1c61a7917f93f97794e4f4a866e74cff6b",
}.items():
    assert git(canonical, "rev-parse", "HEAD:" + name) == identity
lint = subprocess.run([sys.executable, "-I", "tools/lint.py", source, "data/catalog.json"],
                      cwd=canonical, capture_output=True)
(result / "H4-lint.stdout").write_bytes(lint.stdout)
(result / "H4-lint.stderr").write_bytes(lint.stderr)
checked_lint = json.loads(lint.stdout)
assert lint.returncode == 0 and checked_lint["ok"] and not checked_lint["errors"]
assert not lint.stderr
(result / "H4.lean").write_bytes(raw)
save("H4-clean-tree.json", {"commit":git(canonical,"rev-parse","HEAD"),
     "tree":git(canonical,"rev-parse","HEAD^{tree}"),"parent":parent,
     "path":source,"blob":blob,"bytes":len(raw),"sha256":sha256(raw).hexdigest(),
     "upstream_components_checked_at":"ca2504115435fc2cb95eca8dac8ef07b9ce8de2a"})

asset = json.loads((area / "asset.json").read_bytes())
toolchain = root / "toolchain"
toolchain.mkdir(exist_ok=True)
archive = toolchain / asset["name"]
digest = sha256()
size = 0
with urlopen(Request(asset["url"], headers={"User-Agent": "W843 native clean-fork checker"}),
             timeout=90) as response, archive.open("wb") as destination:
    while data := response.read(1 << 20):
        destination.write(data)
        digest.update(data)
        size += len(data)
assert size == asset["size"] and digest.hexdigest() == asset["sha256"]
decompress = subprocess.Popen(["zstd", "-dc", str(archive)], stdout=subprocess.PIPE)
extract = subprocess.run(["tar", "-xf", "-", "-C", str(toolchain)], stdin=decompress.stdout)
decompress.stdout.close()
assert decompress.wait() == 0 and extract.returncode == 0
archive.unlink()
binary = toolchain / "lean-4.33.1-darwin_aarch64/bin"
gnu = subprocess.check_output(["brew", "--prefix", "coreutils"], text=True).strip()
bash = Path(subprocess.check_output(["brew", "--prefix", "bash"], text=True).strip()) / "bin/bash"
environment = {**os.environ, "PATH": str(binary) + os.pathsep + gnu + "/libexec/gnubin" +
               os.pathsep + os.environ["PATH"], "OMA_FC": str(formal), "PYTHONUTF8": "1"}
version = subprocess.check_output([binary / "lean", "--version"], text=True, env=environment)
assert "version 4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
tools = subprocess.check_output([bash, "--noprofile", "--norc", "-c",
    "type -a bash python3 timeout lean lake; python3 -I -c 'import os; print(os.name)'"],
    text=True, env=environment)
assert tools.rstrip().endswith("posix")
save("platform.json", {"system": platform.platform(), "machine": platform.machine(),
                      "lean": version.strip(), "asset": asset, "tools": tools})
with (result / "cache.log").open("wb") as log:
    subprocess.run([binary / "lake", "exe", "cache", "get"], cwd=formal,
                   env=environment, stdout=log, stderr=subprocess.STDOUT, check=True)
assert git(formal / ".lake/packages/mathlib", "rev-parse", "HEAD") == "0df444a360eaa60ab8c11dca51a86af692955474"
checker = canonical / "tools/check.sh"
checker_bytes = checker.read_bytes()
checker_blob = sha1(b"blob " + str(len(checker_bytes)).encode() + b"\0" + checker_bytes).hexdigest()
assert checker_blob == "6098833f653126b3398d5827a352e3c171291b22"
verdict = result / "H4-verdict.json"
command = ["timeout", "-k", "20", "3300", str(bash), str(checker), source, str(verdict)]
started = time.monotonic()
with (result / "H4.stdout").open("wb") as log, (result / "H4.stderr").open("wb") as err:
    run = subprocess.run(command, cwd=canonical, env=environment, stdout=log, stderr=err)
elapsed = time.monotonic() - started
(result / "H4.exit").write_text(str(run.returncode) + "\n")
data = json.loads(verdict.read_bytes()) if verdict.exists() else None
receipt = {"command": command, "working_directory": str(canonical), "exit": run.returncode,
           "seconds": elapsed, "lean": version.strip(), "checker_blob": checker_blob,
           "fork": git(canonical, "rev-parse", "HEAD"),
           "formal": git(formal, "rev-parse", "HEAD"),
           "mathlib": git(formal / ".lake/packages/mathlib", "rev-parse", "HEAD"),
           "source_blob": git(canonical, "rev-parse", "HEAD:" + source),
           "source_sha256": sha256((canonical / source).read_bytes()).hexdigest(),
           "stdout_sha256": sha256((result / "H4.stdout").read_bytes()).hexdigest(),
           "stderr_sha256": sha256((result / "H4.stderr").read_bytes()).hexdigest(),
           "verdict": data}
save("stock-receipt.json", receipt)
print("H4 checker exit", run.returncode, "seconds", elapsed, flush=True)
if verdict.exists():
    print("W843_H4_VERDICT_BASE64=" + base64.b64encode(verdict.read_bytes()).decode("ascii"), flush=True)
for out in ("H4.stdout","H4.stderr"):
    print(out, (result / out).read_text(encoding="utf-8", errors="replace"), flush=True)
assert checker.read_bytes() == checker_bytes
assert run.returncode == 0 and data and data["verdict"] == "accepted"
assert data["file"] == source and data["target"].endswith("_R2.H4") and data["errors"] == []
assert "warning:" not in data["log"] and "error:" not in data["log"]
