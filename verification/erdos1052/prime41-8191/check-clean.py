"""Run the canonical checker on the one-file submission commit."""
from hashlib import sha256
import importlib.util
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys

ROOT = Path.cwd()
CHECKER = ROOT / "canonical"
FORMAL = ROOT / "formal"
OUT = ROOT / "result" / "clean"


def git(*args):
    return subprocess.check_output(["git", "-C", str(CHECKER), *args], text=True).strip()


def validate_checkout():
    pin = json.loads((ROOT / "harness/verification/erdos1052/prime41-8191/clean-input.json").read_bytes())
    assert git("rev-parse", "HEAD") == pin["head"]
    assert git("rev-parse", "HEAD^") == pin["base"]
    assert git("diff", "--name-only", "HEAD^", "HEAD") == pin["file"]
    assert git("rev-parse", "HEAD:" + pin["file"]) == pin["blob"]
    assert sha256((CHECKER / pin["file"]).read_bytes()).hexdigest() == pin["sha256"]
    for path, expected in pin.get("ancestors", {}).items():
        assert git("rev-parse", "HEAD:" + path) == expected, path
    return pin


def main():
    if os.name == "nt":
        shell = 'export PATH="/usr/bin:$(cygpath -u "$GRAPH_LEAN_BIN"):$PATH" LC_ALL=C.UTF-8; exec /usr/bin/python3 -I "$@"'
        script = Path(__file__).resolve().relative_to(ROOT).as_posix()
        return subprocess.call([r"C:\msys64\usr\bin\bash.exe", "--noprofile", "--norc", "-c",
                                shell, "clean-check", script, *sys.argv[1:]])
    pin = validate_checkout()
    path = ROOT/"harness/verification/erdos1052/four-registered-stock/run.py"
    assert sha256(path.read_bytes()).hexdigest() == "60ddfbdb06919e9cae8597f05cdc9d6ca4fc0d369b2df9d1a9aa7f1b6141122b"
    spec = importlib.util.spec_from_file_location("stock_driver", path)
    driver = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(driver)
    if sys.argv[1:] == ["warm"]:
        driver.BASE = pin["head"]
        driver.warm()
        return 0
    assert sys.argv[1:] == ["case", "h1"]
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT/"binding.json").write_text(json.dumps(pin, indent=2)+"\n")
    (OUT/"submitted.lean").write_bytes((CHECKER / pin["file"]).read_bytes())
    helper = runpy.run_path(str(CHECKER / "tools" / "proof_checkout.py"))
    try:
        os.chdir(CHECKER)
        helper["restore"](helper["lint_prerequisites"](pin["file"]), "HEAD")
    finally:
        os.chdir(ROOT)
    assert not git("status", "--porcelain", "--untracked-files=no")
    lint = json.loads(subprocess.check_output(
        [sys.executable, "-I", "tools/lint.py", pin["file"], "data/catalog.json"], cwd=CHECKER))
    assert lint["ok"] and lint["theorem"] == "OMA.solution" and lint["target"] == pin["target"]
    (OUT / "lint.json").write_text(json.dumps(lint, indent=2) + "\n")
    with (OUT / "parent-build.log").open("wb") as log:
        stage = subprocess.run(["/usr/bin/timeout", "120", "lean", "--run", str(CHECKER / "tools/oma_stage.lean"),
                                str(CHECKER), lint["imports"], "--git"], cwd=FORMAL, stdout=log, stderr=log)
        built = None
        if stage.returncode == 0:
            built = subprocess.run(["/usr/bin/timeout", "1500", "lake", "build", lint["imports"]],
                                   cwd=FORMAL, stdout=log, stderr=log).returncode
    (OUT / "parent-build.json").write_text(json.dumps({"stage_exit": stage.returncode, "build_exit": built}))
    command = ["/usr/bin/bash", "tools/check.sh", pin["file"], str(OUT/"verdict.json")]
    (OUT/"command.json").write_text(json.dumps(command))
    env = dict(os.environ, OMA_CHECK_GIT_SOURCE="1", OMA_FC=str(FORMAL))
    with (OUT/"stdout").open("wb") as stdout, (OUT/"stderr").open("wb") as stderr:
        check = subprocess.run(command, cwd=CHECKER, env=env, stdout=stdout, stderr=stderr)
    (OUT/"exit").write_text(str(check.returncode)+"\n")
    verdict = json.loads((OUT/"verdict.json").read_bytes())
    if check.returncode != 0 or verdict.get("verdict") != "accepted":
        raise RuntimeError(str(verdict)[:2000])
    assert verdict["file"] == pin["file"] and verdict["target"] == pin["target"]
    assert verdict["theorem"] == "OMA.solution"
    return 0


if __name__ == "__main__":
    sys.exit(main())
