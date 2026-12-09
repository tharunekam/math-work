"""Authenticate and rebuild the fifteen original 53791 catalogue modules on Windows."""
import hashlib
import json
import os
from pathlib import Path
import platform
import runpy
import shutil
import subprocess
import sys

REPO = Path.cwd()
TMP = Path(os.environ["RUNNER_TEMP"]) / ("p15-" + os.environ["GITHUB_RUN_ID"])
RESULT = REPO / "original-catalogue-results"
ORIGINAL = "9322cd0f539cef7675fccc5ddea5eb2146c7438e"
NATIVE = "4242bf1879c6f38bc3a3e2f9ce9e295429f1c2cf"
REPLAYER = "4e60186097bb43fc61ea8c2b0c0188821a9df1be"
FROZEN = "verification/erdos1052/prime41-tail/finite-classification-4763/"
AUDIT = "Erdos1052.Support53791.Catalogue.covers"


def checkout(path, commit, expected_blob, target):
    raw = subprocess.check_output(["git", "show", commit + ":" + path])
    digest = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    if digest != expected_blob:
        raise ValueError("exact Git object mismatch for " + path)
    target.write_bytes(raw)


def main():
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    if head != os.environ["GITHUB_SHA"] or platform.system() != "Windows":
        raise RuntimeError("the exact Windows checkout is required")
    RESULT.mkdir()
    TMP.mkdir()
    build = TMP / "proof"
    status = {"checkout": head, "platform": platform.platform(), "complete": False}
    try:
        archive, manifest = TMP / "input.zip", TMP / "request.json"
        checker, downloader = TMP / "replay.py", TMP / "loader.py"
        checkout(FROZEN + "native-inputs.zip", ORIGINAL, "cb66222340b78a323c8d2de6290af1afbe205f45", archive)
        checkout(FROZEN + "request.json", ORIGINAL, "18ce59d599dde99aa93abc87314c7627c737b012", manifest)
        checkout("research/erdos1052/prime41-53791-catalogue-d20f94/replay.py", REPLAYER,
                 "b1bb76cc856e4248b682015b7417720c8ff23f65", checker)
        checkout("research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py",
                 NATIVE, "8c0b8fb00eb8392100d37c716d3695d96b1bbb6f", downloader)
        loader = runpy.run_path(str(downloader))
        status["official_release"] = loader["ASSET"]
        loader["TEMP"].mkdir(parents=True)
        lean = loader["toolchain"]()
        kernel = lean.with_name("leanchecker.exe")
        if not kernel.is_file():
            raise FileNotFoundError(kernel)
        env = dict(os.environ, PATH=str(lean.parent) + os.pathsep + os.environ["PATH"],
                   PYTHONUTF8="1", LEAN_NUM_THREADS="1")
        for exe in (lean, kernel):
            if Path(shutil.which(exe.name, path=env["PATH"])).resolve() != exe:
                raise RuntimeError("PATH does not select the authenticated native toolchain")
        subprocess.run([sys.executable, "-X", "utf8", str(checker), str(archive), str(manifest), str(build)],
                       check=True, env=env)
        receipt = json.loads((build / "receipt.json").read_bytes())
        rows = receipt["modules"]
        if len(rows) != 15 or not receipt["initial_output_empty"]:
            raise ValueError("full clean archive replay was not reached")
        for row in rows.values():
            if row["compiler"]["exit"] or row["kernel"]["exit"]:
                raise ValueError("an archived module did not complete both kernel checks")
        env["LEAN_PATH"] = str(build)
        audit = build / "OriginalCatalogueAudit.lean"
        audit.write_bytes(("import Support53791Catalogue\n#check " + AUDIT + "\n#print axioms " + AUDIT + "\n").encode())
        obj = audit.with_suffix(".olean")
        for key, command in [
            ("public_theorem", [str(lean), "-j1", "-DElab.async=false", "-DwarningAsError=true", "--root=.", "-o", obj.name, audit.name]),
            ("public_theorem_kernel", [str(kernel), audit.stem]),
        ]:
            p = subprocess.run(command, cwd=build, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            status[key] = {"exit": p.returncode, "output": p.stdout.decode(), "log_sha256": hashlib.sha256(p.stdout).hexdigest()}
            p.check_returncode()
        status["axioms"] = loader["axioms"](status["public_theorem"]["output"], AUDIT)
        status["audit_olean_sha256"] = hashlib.sha256(obj.read_bytes()).hexdigest()
        status["complete"] = True
    finally:
        if (build / "receipt.json").is_file():
            shutil.copyfile(build / "receipt.json", RESULT / "receipt.json")
        (RESULT / "platform.json").write_bytes((json.dumps(status, indent=2) + "\n").encode())


if __name__ == "__main__":
    main()
