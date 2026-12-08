"""Replay the Sun compact certificates and parity counts on the official Windows kernel."""
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import runpy
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
PROJECT = HERE.parent
WINNING = PROJECT / "primitive-terminals/winning-certificate"
PARITY = PROJECT / "parity-compatible-sieve/kernel"
EXTRA = HERE / "extra"
LOADER_COMMIT = "4242bf1879c6f38bc3a3e2f9ce9e295429f1c2cf"
LOADER_BLOB = "8c0b8fb00eb8392100d37c716d3695d96b1bbb6f"
LOADER_PATH = "research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py"
KERNEL = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
WINDOW = ["SunPowerOrbits.covers", "SunPowerOrbits.rejects", "SunOptimalWindow.complete",
          "SunOptimalWindow.extract", "SunOptimalWindow.gapMod"]
SHAPES = ["SunOptimalPure", "SunOptimalFirstEven", "SunOptimalSecondEven"]
PARITY_MODULES = ["SunParitySieveCell", "SunParitySieveCount", "SunParitySieveEveryColumn", "SunParitySieveMany"]
PARITY_NAMES = ["scaled_escape", "two_columns", "scaled_injective", "count_of_injective_offsets",
                "parity_six_square", "many_at_shape", "parity_many_of_injective", "parity_twenty_seven_square"]
IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*\Z")
IMPORT = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+([^\n]+)", re.MULTILINE)
OUT = Path("results").resolve()


def git(directory, *args):
    return subprocess.check_output(["git", "-C", str(directory), *args], text=True, encoding="utf-8").strip()


def metadata(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def snapshot():
    target = OUT / "receipt.json"
    temp = OUT / "receipt.tmp"
    temp.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    temp.replace(target)


def committed(path):
    rel = path.relative_to(REPO).as_posix()
    data = path.read_bytes()
    row = metadata(data)
    if git(REPO, "rev-parse", "HEAD:" + rel) != row["git_blob"]:
        raise ValueError("checkout differs from the Git blob for " + rel)
    report["inputs"][rel] = row
    return data


def command(args, cwd, family, label, deadline, env=None):
    log = OUT / "logs" / (family["id"] + "-" + label + ".log")
    record = {"name": label, "argv": [str(arg) for arg in args], "cwd": str(cwd),
              "log": log.relative_to(OUT).as_posix(), "status": "running"}
    family["steps"].append(record)
    snapshot()
    start = time.monotonic()
    try:
        remaining = deadline - start
        if remaining <= 0:
            raise TimeoutError("family time allocation exhausted")
        with log.open("wb") as stream:
            result = subprocess.run(args, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT,
                                    timeout=remaining)
        record["exit"] = result.returncode
        if result.returncode:
            print(log.read_text(encoding="utf-8", errors="replace")[-8000:], flush=True)
            raise RuntimeError(f"{label} exited {result.returncode}")
        record["status"] = "passed"
    except Exception as error:
        record.update(status="failed", error=f"{type(error).__name__}: {error}")
        raise
    finally:
        record["seconds"] = round(time.monotonic() - start, 3)
        print(f"{family['id']} / {label}: {record['status']} ({record['seconds']}s)", flush=True)
        snapshot()
    return log.read_text(encoding="utf-8", errors="replace")


class Stage:
    def __init__(self, path, overlay=None):
        self.path = path
        self.overlay = overlay or {}
        self.done = set()
        (path / "lemmas").mkdir(parents=True)

    def prepare(self, roots):
        ordered = []
        visiting = set()
        seen = set()

        def visit(name):
            if name in seen:
                return
            if not IDENT.fullmatch(name) or not name.startswith("lemmas."):
                raise ValueError("invalid local module " + name)
            if name in visiting:
                raise ValueError("import cycle at " + name)
            visiting.add(name)
            rel = Path(*name.split(".")).with_suffix(".lean")
            path = self.path / rel
            origin = self.overlay.get(name, REPO / rel)
            data = origin.read_bytes() if origin.is_relative_to(OUT) else committed(origin)
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
            for line in IMPORT.findall(data.decode("utf-8-sig")):
                for dep in line.split("--", 1)[0].split():
                    if dep.startswith("lemmas."):
                        visit(dep)
            visiting.remove(name)
            seen.add(name)
            ordered.append(name)

        for root in roots:
            visit(root)
        return ordered

    def verify(self, lean, checker, parse_axioms, roots, declarations, family, deadline):
        order = self.prepare(roots)
        family["order"] = order
        env = {**os.environ, "LEAN_PATH": str(self.path), "LEAN_NUM_THREADS": "1"}
        for name in order:
            rel = Path(*name.split("."))
            obj = self.path / rel.with_suffix(".olean")
            if name not in self.done:
                command([lean, "-j1", "-DwarningAsError=true", "-o", rel.with_suffix(".olean"),
                         rel.with_suffix(".lean")], self.path, family, "compile-" + name, deadline, env)
                if not obj.is_file():
                    raise FileNotFoundError(obj)
                self.done.add(name)
            family.setdefault("objects", {})[name] = metadata(obj.read_bytes())
        audit = self.path / "PointwiseAudit.lean"
        if not all(IDENT.fullmatch(x) for x in declarations) or not declarations:
            raise ValueError("invalid or empty declarations")
        audit.write_bytes(("\n".join(["prelude", *("import " + x for x in roots),
                                      *("#print axioms " + x for x in declarations), ""])).encode())
        audit_out = OUT / (family["id"] + "-audit.lean")
        audit_out.write_bytes(audit.read_bytes())
        failures = []
        try:
            output = command([lean, "-j1", "-DwarningAsError=true", audit.name], self.path, family,
                             "axioms", deadline, env)
            family["axioms"] = {decl: parse_axioms(output, decl) for decl in declarations}
        except Exception as error:
            failures.append("axiom audit: " + str(error))
        try:
            output = command([checker, "-v", *order], self.path, family, "kernel", deadline, env)
            replayed = {line.strip().removeprefix("replaying ") for line in output.splitlines()
                        if line.strip().startswith("replaying ")}
            if set(order) - replayed:
                raise ValueError("kernel omitted " + ", ".join(sorted(set(order) - replayed)))
            family["replayed"] = sorted(replayed)
        except Exception as error:
            failures.append("kernel replay: " + str(error))
        if failures:
            raise ValueError(" | ".join(failures))


def run_all():
    head = git(REPO, "rev-parse", "HEAD")
    report.update(commit=head, workflow_blob=git(REPO, "rev-parse", "HEAD:.github/workflows/sun-pointwise-certificates.yml"),
                  git_tree=git(REPO, "rev-parse", "HEAD^{tree}"),
                  workflow=os.environ.get("GITHUB_WORKFLOW_REF"), run_id=os.environ["GITHUB_RUN_ID"],
                  run_attempt=os.environ.get("GITHUB_RUN_ATTEMPT"))
    if head != os.environ["GITHUB_SHA"]:
        raise ValueError("checkout differs from the triggered commit")
    committed(HERE / "check.py")
    loader_repo = REPO.parent / "native-loader"
    loader = loader_repo / LOADER_PATH
    if git(loader_repo, "rev-parse", "HEAD") != LOADER_COMMIT or metadata(loader.read_bytes())["git_blob"] != LOADER_BLOB:
        raise ValueError("unrecognized official distribution loader")
    api = runpy.run_path(str(loader))
    if api["KERNEL"] != KERNEL:
        raise ValueError("unexpected compiler commit in pinned loader")
    api["TEMP"].mkdir(parents=True, exist_ok=True)
    report.update(loader_commit=LOADER_COMMIT, loader_blob=LOADER_BLOB, official_asset=api["ASSET"])
    snapshot()
    lean = api["toolchain"]()
    version = subprocess.check_output([lean, "--version"], text=True, encoding="utf-8").strip()
    report["lean_version"] = version
    print(version, flush=True)
    if "version 4.33.1" not in version or KERNEL not in version:
        raise ValueError("official Lean version or commit differs")
    checker = lean.with_name("leanchecker.exe")
    if not checker.is_file():
        raise FileNotFoundError(checker)
    temp = Path(os.environ["RUNNER_TEMP"]) / ("sun-pointwise-" + os.environ["GITHUB_RUN_ID"] +
                                             "-" + os.environ.get("GITHUB_RUN_ATTEMPT", "1"))
    overlay = {"lemmas." + name: PARITY / (name + ".lean") for name in PARITY_MODULES}
    generated = OUT / "generated/lemmas"
    generated.mkdir(parents=True)
    winning_stage = Stage(temp / "winning")
    win_ready = False

    def winning(family, deadline, shape):
        nonlocal win_ready
        if not win_ready:
            generator = WINNING / "generate_lean.py"
            committed(generator)
            committed(WINNING / "certificates.json")
            output = command([sys.executable, "-X", "utf8", "-I", generator, generated, "--chunk-size", "12"],
                             REPO, family, "generate", deadline)
            names = output.splitlines()
            if len(names) != len(set(names)) or not all(name in names for name in SHAPES):
                raise ValueError("unexpected generator module list")
            for name in names:
                if not IDENT.fullmatch(name) or "." in name:
                    raise ValueError("invalid generated module name")
                file = generated / (name + ".lean")
                # The generator uses text mode. Keep artifact hashes identical across host platforms.
                data = file.read_text(encoding="utf-8").encode("utf-8")
                file.write_bytes(data)
                report["generated"][name] = metadata(data)
                winning_stage.overlay["lemmas." + name] = file
            win_ready = True
        winning_stage.verify(lean, checker, api["axioms"], ["lemmas." + shape],
                             [*WINDOW, shape + ".complete_pair"], family, deadline)

    def parity(family, deadline):
        Stage(temp / "parity", overlay).verify(
            lean, checker, api["axioms"], ["lemmas.SunParitySieveMany"],
            ["SunParitySieve." + name for name in PARITY_NAMES], family, deadline)

    def extra(family, deadline):
        entries = json.loads(committed(EXTRA / "roots.json"))
        if not isinstance(entries, list) or not entries:
            raise ValueError("roots.json must contain one or more module/declarations objects")
        roots, decls = [], []
        for entry in entries:
            roots.append(entry["module"])
            if not isinstance(entry["declarations"], list) or not entry["declarations"]:
                raise ValueError("each extra root must provide a list of declarations")
            decls.extend(entry["declarations"])
        custom = {**overlay, **{"lemmas." + f.stem: f for f in EXTRA.glob("*.lean")}}
        Stage(temp / "extra", custom).verify(lean, checker, api["axioms"], roots, decls, family, deadline)

    jobs = [("parity", 18, parity)]
    if (EXTRA / "roots.json").exists():
        jobs.append(("extra", 12, extra))
    jobs += [(name, 20, lambda f, d, name=name: winning(f, d, name)) for name in SHAPES]
    for i, (key, weight, check) in enumerate(jobs):
        family = {"id": key, "status": "running", "steps": []}
        report["families"][key] = family
        now = time.monotonic()
        # Reserve time for the other fixed-input proofs and for uploading partial evidence.
        deadline = now + max(0, STOP - now) * weight / sum(w for _, w, _ in jobs[i:])
        try:
            check(family, deadline)
            family["status"] = "passed"
        except Exception as error:
            family.update(status="failed", error=f"{type(error).__name__}: {error}")
            print(f"{key}: {family['error']}", flush=True)
        snapshot()
    return all(row["status"] == "passed" for row in report["families"].values())


if __name__ == "__main__":
    STOP = time.monotonic() + 80 * 60
    OUT.mkdir(exist_ok=True)
    (OUT / "logs").mkdir(exist_ok=True)
    report = {"schema": 1, "kernel_commit": KERNEL, "platform": platform.platform(),
              "machine": platform.machine(), "inputs": {}, "generated": {}, "families": {}, "complete": False}
    snapshot()
    try:
        report["complete"] = run_all()
    except Exception as error:
        report["setup_error"] = f"{type(error).__name__}: {error}"
        raise
    finally:
        snapshot()
    sys.exit(0 if report["complete"] else 1)
