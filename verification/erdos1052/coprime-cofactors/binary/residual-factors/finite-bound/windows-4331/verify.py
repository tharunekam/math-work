"""Stock Windows replay of the source-pinned original and four-prime finite bounds."""
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys

ORIGINAL = "0d3313fc97013b02f05cfcb4fd1f95a53d9a212e"
FOUR = "cb3ebbbcf733e580193808923dcdd887cfe01427"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
LOADER = "research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py"
PREP = "verification/erdos1052/coprime-cofactors/binary/residual-factors/triple-exclusion/prepare_sources.py"
PARENT = "OMAReductions/R_Erdos1052_erdos_1052_R1"
DEEP = PARENT + "_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1"
ORDER = {
    "ResidualImports": "60df043a85189912303818a547d9e94f6b2842fb63703c4a53bfee611a4f66ff",
    "FormalConjectures/ErdosProblems/1052": "8287d4541b10bc1b6cd120d94e2cb9a92ee6a43bc57bad6cfedfcbf52463314e",
    PARENT: "96c85765a98f7ecef3eddd66ad85256c451eec5708f1bdb6970d1896c3cba45c",
    DEEP: "6d1c2266b01cec48043740014df8a0d8d4258677807ad0b8caca2760f8b175bf",
    "Repeated53Levels": "6fd696179e79a7b9d1302a2fafe812e6d2ac0a958bf886d36bda3ff113a8ec26",
    "BinaryResidualTripleExclusions": "9218d2275afe55a4423f950c7430a4e3e0b93cb833c0d2eec6c3711b774df3af",
    "UnitaryOrdinaryPaths": "240e13a05ca3823f1951a4aba758e0fa7d8601b39d53655bc3123c904fb47b30",
    "Unitary53OddPaths": "074e27bbb48e0c41e716af6574b634b4c22d840b7d356b06bfd596049b28dbae",
    "BinaryLeastPrimeCertificates": "391cce8b85502e86795927c0c7a2adf0fecfc766c370a426096048ea6a98f97f",
    "BinaryResidualFiniteBound": "c84b38a3006ef9ddf47f850569aa2e237c3823560ec68068e1f752192d8aae50",
}
ORIGINAL_BLOBS = {
    "BinaryResidualTripleExclusions": "5a9651b21854cd07c2f4aaf70dea302ccd42d267",
    "BinaryLeastPrimeCertificates": "166aa8bbcd414456d399b59bf6f800e336608289",
    "BinaryResidualFiniteBound": "f38658601a5903f3560bf27c2415e1461f915edd",
}
FOUR_BLOBS = {
    "BinaryResidualTripleExclusions": "fae1ee6cc30ab4d73768ed909181ad7922bcb150",
    "BinaryLeastPrimeCertificates": "a81d82b72efd6c2eb8ed1e816969b54fda714653",
    "BinaryResidualFiniteBound": "f38658601a5903f3560bf27c2415e1461f915edd",
    "BinaryFourPrimeFiniteBound": "c06dad222fdf0c20333f121a22a4170671eabd69",
    "BinaryResidualMultiplicities": "caeb64f6726327217ec5f12f60b6f9f4e29fe3d1",
}
ORIGINAL_AUDITS = [
    "BinaryResidualFiniteBound.prime_gt_4096",
    "BinaryResidualFiniteBound.prime_gt_4096_of_three",
    "BinaryResidualFiniteBound.sixty_five_dvd_of_three",
    "BinaryResidualTripleExclusions.exclusions",
]
RESEARCH_AUDITS = ["BinaryFourPrimeFiniteBound.prime_gt_4096", "BinaryLeastPrime53.finite_alternatives_unconditional", "BinaryResidualMultiplicities.exclusions"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def require(test, message):
    if not test:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])

def revision(repo, rev):
    require(git(repo, "rev-parse", "HEAD").decode().strip() == rev, f"wrong revision: {repo}")

def pinned(repo, path, expected):
    data = git(repo, "cat-file", "blob", "HEAD:" + path)
    require(blob(data) == expected, f"wrong Git blob: {path}")
    return data

def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def save(path, data):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    tmp.replace(path)

class Receipt:
    def __init__(self, dest, **details):
        self.dest = dest
        dest.mkdir(parents=True)
        self.data = {"status": "running", "started_utc": utc(), **details, "commands": []}
        self.flush()

    def flush(self):
        save(self.dest / "receipt.json", self.data)

    def run(self, label, command, cwd, env=None):
        command = [str(item) for item in command]
        log = self.dest / (label.replace("/", ".") + ".log")
        record = {"label": label, "argv": command, "cwd": str(cwd), "started_utc": utc(), "log": log.name}
        self.data["commands"].append(record)
        self.flush()
        print(label, flush=True)
        with log.open("wb") as stream:
            proc = subprocess.run(command, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT)
        record.update(exit=proc.returncode, finished_utc=utc(), log_sha256=sha(log.read_bytes()))
        self.flush()
        if proc.returncode:
            print(log.read_bytes()[-8000:].decode("utf-8", "replace"), flush=True)
            raise RuntimeError(f"{label} exited {proc.returncode}")
        return log

    def passed(self):
        self.data.update(status="passed", finished_utc=utc())
        self.flush()

def prepare(original, stage, rec):
    revision(original, ORIGINAL)
    prep = stage.parent / "prepare_sources.py"
    prep.write_bytes(pinned(original, PREP, "ff23d0cbbbb47d32f3b15b11b9af66010b9c5915"))
    rec.run("canonical-source-preparation", [sys.executable, "-I", prep, stage], stage.parent)
    for name, expected in ORIGINAL_BLOBS.items():
        (stage/(name+".lean")).write_bytes(pinned(original, "lemmas/"+name+".lean", expected))
    require((stage/"order.txt").read_text(encoding="utf-8").splitlines() == list(ORDER), "incorrect build order")
    for name, expected in ORDER.items():
        path = stage/(name+".lean")
        # Python's committed generator uses text writes. Recover the prescribed Git LF bytes on Windows.
        data = path.read_bytes().replace(b"\r\n", b"\n")
        require(sha(data) == expected, f"staged digest changed: {name}")
        path.write_bytes(data)
    rec.data["source_sha256"] = ORDER
    rec.flush()

def select_sources(four, stage):
    revision(four, FOUR)
    stage.mkdir()
    for name, expected in FOUR_BLOBS.items():
        (stage/(name+".lean")).write_bytes(pinned(four, "lemmas/"+name+".lean", expected))

def check_stage(stage, order, imports, audit_names, lean, package_paths, rec, audit_imports):
    env = {**os.environ, "LEAN_PATH": os.pathsep.join(map(str, [stage, *imports, *package_paths])),
           "LEAN_NUM_THREADS": "1"}
    rec.data["lean_path"] = env["LEAN_PATH"]
    rec.data["source_sha256"] = {n: sha((stage/(n+".lean")).read_bytes()) for n in order}
    rec.data["object_sha256"] = {}
    rec.flush()
    for name in order:
        rec.run("compile-"+name, [lean, "-j1", "-DwarningAsError=true", "-o", name+".olean", name+".lean"], stage, env)
        rec.data["object_sha256"][name] = sha((stage/(name+".olean")).read_bytes())
        rec.flush()
    audit = stage/"FiniteAxioms.lean"
    audit.write_bytes(("".join("import "+n+"\n" for n in audit_imports)+"".join("#print axioms "+x+"\n" for x in audit_names)).encode())
    out = rec.run("axioms", [lean, "-j1", "-DwarningAsError=true", audit.name], stage, env)
    found = {}
    for name in audit_names:
        pat = r"^'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]+)\]"
        matches = re.findall(pat, out.read_text(encoding="utf-8"), flags=re.M)
        require(len(matches) == 1, f"missing or repeated axiom report: {name}")
        values = [x.strip() for x in matches[0].split(",")]
        require(set(values) == ALLOWED and len(values) == len(ALLOWED), f"unexpected axioms: {name}: {values}")
        found[name] = values
    rec.data["axioms"] = found
    rec.flush()
    for name in order:
        module = name.replace("/", ".")
        # leanchecker accepts prefix targets. This unique namespace avoids numeric-name quoting
        # differences between Lean source syntax, its Name parser, and Windows argument handling.
        target = "FormalConjectures.ErdosProblems" if name == "FormalConjectures/ErdosProblems/1052" else module
        replay = rec.run("kernel-"+name, [lean.with_name("leanchecker.exe"), "-v", target], stage, env)
        checked = [line[len("replaying "):].strip() for line in replay.read_text(encoding="utf-8").splitlines() if line.startswith("replaying ")]
        require(len(checked) == 1 and checked[0].replace("«", "").replace("»", "") == module,
                f"expected exactly one kernel replay for {module}, found {checked}")
    rec.passed()

def main():
    root = Path.cwd()
    result = root/"result"
    original, four, formal = (root/n for n in ("original", "four", "formal"))
    temp = Path(os.environ["RUNNER_TEMP"])/"finite133-replay"
    temp.mkdir()
    orig_stage, four_stage = temp/"original", temp/"four"
    setup = Receipt(result/"setup", toolchain=LEAN, formal=FORMAL, mathlib=MATHLIB)
    previous = setup
    try:
        prepare(original, orig_stage, setup)
        revision(formal, FORMAL)
        loader_repo = root/"native-loader"
        loader = loader_repo/LOADER
        loader_hash = "8c0b8fb00eb8392100d37c716d3695d96b1bbb6f"
        require(blob(loader.read_bytes()) == loader_hash, "Windows release loader changed")
        api = runpy.run_path(str(loader))
        api["TEMP"].mkdir(exist_ok=True)
        lean = api["toolchain"]()
        os.environ["PATH"] = str(lean.parent) + os.pathsep + os.environ["PATH"]
        version = setup.run("lean-version", [lean, "--version"], formal).read_text(encoding="utf-8")
        require(LEAN in version and "version 4.33.1" in version, version)
        setup.data["release_asset"] = api["ASSET"]
        setup.data["lean_version"] = version.strip()
        lake = lean.with_name("lake.exe")
        needed = [line.split()[1] for line in (orig_stage/"ResidualImports.lean").read_text().splitlines()]
        setup.run("targeted-mathlib-cache", [lake, "exe", "cache", "get", *needed], formal)
        manifest = json.loads((formal/"lake-manifest.json").read_bytes())
        pkgs = formal/".lake/packages"
        paths = []
        pins = {}
        for pkg in manifest["packages"]:
            if pkg["type"] == "git":
                revision(pkgs/pkg["name"], pkg["rev"])
                pins[pkg["name"]] = pkg["rev"]
            paths.append((pkgs/pkg["name"]/".lake/build/lib/lean").resolve())
        require(pins.get("mathlib") == MATHLIB, "unexpected Mathlib revision")
        for module in needed:
            require(any((p/(module.replace(".", "/")+".olean")).is_file() for p in paths), module)
        setup.data["packages"] = pins
        setup.passed()
        previous = Receipt(result/"original", source_revision=ORIGINAL)
        check_stage(orig_stage, list(ORDER), [], ORIGINAL_AUDITS, lean, paths, previous, ["BinaryResidualFiniteBound"])
        # Only the seven unmodified ancestor artifacts are exposed to the four-prime build.
        # All changed dependencies and their transitive consumer are recompiled in fresh directories.
        previous = Receipt(result/"four", source_revision=FOUR, shared_ancestors_revision=ORIGINAL)
        shared = temp/"unchanged"
        for name in ORDER.keys() - FOUR_BLOBS.keys():
            src = orig_stage/(name+".olean")
            dest = shared/(name+".olean")
            dest.parent.mkdir(parents=True, exist_ok=True)
            for ext in (".olean", ".olean.server", ".olean.private", ".ir.sig", ".ir"):
                part = src.with_suffix(ext)
                if part.is_file():
                    shutil.copyfile(part, dest.with_suffix(ext))
        select_sources(four, four_stage)
        check_stage(four_stage, list(FOUR_BLOBS), [shared], RESEARCH_AUDITS, lean, paths, previous,
                    ["BinaryFourPrimeFiniteBound", "BinaryResidualMultiplicities"])
    except BaseException as exc:
        if previous.data["status"] != "passed":
            previous.data.update(status="failed", error=repr(exc), finished_utc=utc())
            previous.flush()
        raise

if __name__ == "__main__":
    main()
