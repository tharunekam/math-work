"""Replay all 42 factorial-certificate modules using the official Windows Lean release."""
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import platform
import runpy
import shutil
import subprocess
import sys

SOURCE = Path(__file__).resolve().parent
REPO = Path.cwd()
RESULT = REPO / "windows-factorial-result"
TEMP = Path(os.environ["RUNNER_TEMP"]) / ("cat53791-" + os.environ["GITHUB_RUN_ID"])
NATIVE = "4242bf1879c6f38bc3a3e2f9ce9e295429f1c2cf"
LOADER = "research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py"
INTERVAL = "a23f8980433a08c79cf98b843b4a5b002b4f5fb9"
TABLE = "research/erdos1052/prime41-53791-catalogue-d20f94/factorial-intervals/factorial-intervals.json"
LABEL = "Erdos1052.Catalogue53791.Factorial."


def git(*args):
    return subprocess.check_output(["git", *args], cwd=REPO)


def main():
    if platform.system() != "Windows" or git("rev-parse", "HEAD").decode().strip() != os.environ["GITHUB_SHA"]:
        raise RuntimeError("the exact native Windows checkout is required")
    RESULT.mkdir()
    TEMP.mkdir()
    raw = git("show", NATIVE + ":" + LOADER)
    if sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() != "8c0b8fb00eb8392100d37c716d3695d96b1bbb6f":
        raise ValueError("pinned release loader differs")
    loader_path = TEMP / "loader.py"
    loader_path.write_bytes(raw)
    loader = runpy.run_path(str(loader_path))
    loader["TEMP"].mkdir(parents=True)
    table = TEMP / "intervals.json"
    data = git("show", INTERVAL + ":" + TABLE)
    if sha256(data).hexdigest() != "f2978af2011fa00a0bc017e413b0d6e90233fd131d095b33e14ef7fe73ac34b7":
        raise ValueError("pinned interval evidence differs")
    table.write_bytes(data)
    status = {"checkout": os.environ["GITHUB_SHA"], "platform": platform.platform(),
              "release": loader["ASSET"], "release_loader_commit": NATIVE,
              "interval_commit": INTERVAL, "interval_sha256": sha256(data).hexdigest(),
              "complete": False}
    build = TEMP / "proof"
    try:
        lean = loader["toolchain"]()
        checker = lean.with_name("leanchecker.exe")
        if not checker.is_file():
            raise FileNotFoundError(checker)
        env = dict(os.environ, PYTHONUTF8="1", PATH=str(lean.parent) + os.pathsep + os.environ["PATH"])
        for exe in (lean, checker):
            if Path(shutil.which(exe.name, path=env["PATH"])).resolve() != exe:
                raise RuntimeError("PATH does not select the authenticated release")
        subprocess.run([sys.executable, "-X", "utf8", str(SOURCE / "replay_factorial.py"),
                        str(REPO), str(table), str(build), "--chunk-log", "10", "--focused-from", "4"],
                       env=env, check=True)
        proof = json.loads((build / "receipt.json").read_bytes())
        if len(proof["modules"]) != 42:
            raise ValueError("incomplete module closure")
        for name, row in proof["modules"].items():
            if row["compiler"]["exit"] or row["independent_checker"]["exit"]:
                raise ValueError("kernel replay failed for " + name)
        for module, name in [("CatalogueFactorialValue", "factorial_residue"),
                             ("CatalogueFactorialPrimes", "all_305_noProperDivisor")]:
            output = proof["modules"][module]["compiler"]["output"]
            values = loader["axioms"](output, LABEL + name)
            if set(values) - {"propext", "Quot.sound"}:
                raise ValueError("unexpected axiom in the core factorial proof")
            status.setdefault("endpoint_axioms", {})[LABEL + name] = values
        status["complete"] = True
    finally:
        if (build / "receipt.json").is_file():
            shutil.copyfile(build / "receipt.json", RESULT / "receipt.json")
        (RESULT / "platform.json").write_bytes((json.dumps(status,indent=2)+"\n").encode())


if __name__ == "__main__":
    main()
