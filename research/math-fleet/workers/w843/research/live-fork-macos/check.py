"""Run the unmodified canonical checker on the verified one-file live fork."""
from hashlib import sha1, sha256
from pathlib import Path
from urllib.request import Request, urlopen
import json
import os
import platform
import runpy
import subprocess
import time

root = Path.cwd()
area = Path(__file__).resolve().parent
result = root / "result"
result.mkdir(exist_ok=True)
formal = root / "formal"
canonical = root / "canonical"
source = "reductions/Erdos687.erdos_687.parts.iii.R3.H1.R1.H1.R2.lean"


def save(name, value):
    (result / name).write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()


assert platform.system() == "Darwin" and platform.machine() == "arm64"
assert git(formal, "rev-parse", "HEAD") == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
runpy.run_path(str(area / "fork_check.py"))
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
verdict = result / "Reduction-verdict.json"
command = ["timeout", "-k", "20", "3300", str(bash), str(checker), source, str(verdict)]
started = time.monotonic()
with (result / "Reduction.stdout").open("wb") as log, (result / "Reduction.stderr").open("wb") as err:
    run = subprocess.run(command, cwd=canonical, env=environment, stdout=log, stderr=err)
elapsed = time.monotonic() - started
(result / "Reduction.exit").write_text(str(run.returncode) + "\n")
data = json.loads(verdict.read_bytes()) if verdict.exists() else None
receipt = {"command": command, "working_directory": str(canonical), "exit": run.returncode,
           "seconds": elapsed, "lean": version.strip(), "checker_blob": checker_blob,
           "fork": git(canonical, "rev-parse", "HEAD"),
           "formal": git(formal, "rev-parse", "HEAD"),
           "mathlib": git(formal / ".lake/packages/mathlib", "rev-parse", "HEAD"),
           "source_blob": git(canonical, "rev-parse", "HEAD:" + source),
           "source_sha256": sha256((canonical / source).read_bytes()).hexdigest(),
           "stdout_sha256": sha256((result / "Reduction.stdout").read_bytes()).hexdigest(),
           "stderr_sha256": sha256((result / "Reduction.stderr").read_bytes()).hexdigest(),
           "verdict": data}
save("stock-receipt.json", receipt)
print(json.dumps({"exit": run.returncode, "seconds": elapsed, "verdict": data}), flush=True)
assert checker.read_bytes() == checker_bytes
assert run.returncode == 0 and data and data["verdict"] == "accepted"
