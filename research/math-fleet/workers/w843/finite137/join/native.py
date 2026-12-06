"""Reproduce the published cutoff-137 sources and join original kernel-checked objects on Windows."""
from hashlib import sha1, sha256
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path.cwd()
WORKER = ROOT / "evidence/research/math-fleet/workers/w843"
DATA = WORKER / "finite137"
SHARED = WORKER / "finite-next"
FORMAL = ROOT / "formal"
RESULT = ROOT / "results"


def read(path):
    return json.loads(path.read_bytes())


def pinned_module(name, path, expected):
    raw = path.read_bytes()
    if sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() != expected:
        raise ValueError("unexpected source for " + name)
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def python(path, *args):
    return [sys.executable, "-X", "utf8", "-I", str(path), *map(str,args)]


def run_file(command, output):
    with output.open("wb") as stream:
        subprocess.run(list(map(str,command)), check=True, stdout=stream)


def reproduce(temp, output):
    manifest = read(DATA / "compact/aligned-manifest.json")
    if (manifest["explicit_leaves"], manifest["expanded_leaves"]) != (29576, 113947):
        raise ValueError("unexpected certificate size")
    witness = DATA / "witness137.json"
    expanded, baseline = temp / "expanded.json", temp / "baseline"
    subprocess.run(["node", SHARED / "replay-aligned.mjs", DATA / "compact", DATA / "alignment.json", expanded], check=True)
    if sha256(expanded.read_bytes()).hexdigest() != manifest["expanded_sha256"]:
        raise ValueError("wrong expanded source")
    bigint, integers = RESULT / "bigint.json", RESULT / "integers.json"
    run_file(["node", SHARED / "replay-pair.mjs", expanded, witness], bigint)
    run_file(python(SHARED / "replay-pair.py", expanded, witness), integers)
    checked = read(bigint)
    if checked != read(DATA / "compact/aligned-bigint.json"):
        raise ValueError("BigInt replay differs from the immutable source")
    checked["primorial"] = int(checked["primorial"])
    checked["consecutive_units"] = list(map(int,checked["consecutive_units"]))
    independent = read(integers)
    if independent.pop("certificate_sha256") != manifest["expanded_sha256"] or checked != independent:
        raise ValueError("independent certificate replay differs")
    subprocess.run(python(SHARED / "export.py", expanded, integers, baseline), check=True)
    contract = RESULT / "contract.json"
    subprocess.run(python(DATA / "compose.py", baseline, DATA, output, contract), check=True)
    repeat, another = temp / "repeat", temp / "repeat-contract.json"
    subprocess.run(python(DATA / "compose.py", baseline, DATA, repeat, another), check=True)
    hashes = lambda folder: {p.name:sha256(p.read_bytes()).hexdigest() for p in folder.iterdir()}
    actual = hashes(output)
    if actual != hashes(repeat) or contract.read_bytes() != another.read_bytes():
        raise ValueError("source regeneration differs on the original target platform")
    (RESULT / "all-source-hashes.json").write_text(json.dumps(actual,indent=2)+"\n",encoding="utf-8",newline="\n")
    return contract


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    RESULT.mkdir()
    helper = pinned_module("canonical_windows", WORKER / "late-primes/review/windows/canonical.py",
                           "5d0e401fffea739cce09b391d629a619163b3fa6")
    if (helper.head(ROOT / "evidence") != os.environ["GITHUB_SHA"] or helper.head(FORMAL) != helper.FORMAL_COMMIT
            or sha256((FORMAL / "lake-manifest.json").read_bytes()).hexdigest() != helper.MANIFEST_SHA
            or (FORMAL / "lean-toolchain").read_text(encoding="utf-8").strip() != "leanprover/lean4:v4.33.1"):
        raise ValueError("checkout or canonical manifest differs")
    loader_root = ROOT / "native-loader"
    if helper.head(loader_root) != helper.LOADER_COMMIT:
        raise ValueError("native release loader checkout differs")
    loader = pinned_module("canonical_windows_asset", loader_root / helper.LOADER_PATH, helper.LOADER_BLOB)
    loader.TEMP.mkdir(parents=True)
    lean = loader.toolchain()
    lake = lean.parent / "lake.exe"
    env = {**os.environ, "PATH":str(lean.parent)+os.pathsep+os.environ["PATH"]}
    version = subprocess.check_output([str(lean),"--version"], text=True, encoding="utf-8").strip()
    if "version 4.33.1" not in version or helper.KERNEL not in version:
        raise ValueError("unexpected native compiler")
    tmp = Path(os.environ["RUNNER_TEMP"])
    with TemporaryDirectory(dir=tmp) as short:
        root = Path(short)
        generated = root / "sources"
        with TemporaryDirectory(dir=root) as scratch:
            contract = reproduce(Path(scratch), generated)
        helper.checked_command([lake, "exe", "cache", "get"], env, "mathlib-cache")
        for package in read(FORMAL / "lake-manifest.json")["packages"]:
            if package["type"] == "git" and helper.head(FORMAL / ".lake/packages" / package["name"]) != package["rev"]:
                raise ValueError("Mathlib package checkout differs")
        if helper.head(FORMAL / ".lake/packages/mathlib") != helper.MATHLIB_COMMIT:
            raise ValueError("unexpected Mathlib checkout")
        helper.checked_command([lake,"build","FormalConjectures/ErdosProblems/687.lean"],env,"canonical-import")
        obj = FORMAL / ".lake/build/lib/lean/FormalConjectures/ErdosProblems/687.olean"
        receipt = {"worker":os.environ["GITHUB_SHA"],"platform":sys.platform,"lean":version,
                   "compiler_sha256":sha256(lean.read_bytes()).hexdigest(),"formal":helper.FORMAL_COMMIT,
                   "mathlib":helper.MATHLIB_COMMIT,"canonical_olean_sha256":sha256(obj.read_bytes()).hexdigest()}
        helper.save(RESULT / "environment.json",receipt)
        helper.checked_command([lake,"env",*python(DATA / "join/restore.py",generated,contract,
                              DATA / "join/accepted-archives.json",root / "objects",RESULT / "receipts",SHARED / "check.py")],
                              env,"canonical-cutoff-137")
        complete = read(RESULT / "receipts/complete137.json")
        if (complete["exit"] != 0 or complete["axiom_reports"] != 34
                or "Fleet687.Exact137.exact_on_interval" not in complete["declarations"]):
            raise ValueError("missing final canonical theorem")
        tail = RESULT / "final-sources"
        tail.mkdir()
        for row in read(RESULT / "receipts/commands.json"):
            shutil.copyfile(generated / (row["module"]+".lean"), tail / (row["module"]+".lean"))
        print(json.dumps(complete, sort_keys=True),flush=True)


if __name__ == "__main__":
    main()
