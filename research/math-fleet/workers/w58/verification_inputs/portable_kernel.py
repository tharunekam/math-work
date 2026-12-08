"""Pinned native checker for the current W58 proof batches."""

import base64
import graphlib
import hashlib
import io
import json
import os
import pathlib
import platform
import re
import shutil
import subprocess
import sys
import time
import urllib.error
import urllib.request
import zipfile

sys.stdout.reconfigure(encoding="utf-8", errors="backslashreplace")
sys.stderr.reconfigure(encoding="utf-8", errors="backslashreplace")

WORKSPACE = pathlib.Path(os.environ["GITHUB_WORKSPACE"])
EVIDENCE = WORKSPACE / "evidence"
FORMAL = WORKSPACE / "formal"
RESULTS = pathlib.Path(os.environ["RUNNER_TEMP"]) / "w58-kernel-receipts"
RESULTS.mkdir(parents=True, exist_ok=True)
FORMAL_COMMIT = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_COMMIT = "0df444a360eaa60ab8c11dca51a86af692955474"
TOOLCHAIN = "leanprover/lean4:v4.33.1"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

PINNED = {
    "research/math-fleet/workers/w58/no_two/EmptySquareRungs.lean": "31ab4b639ce00b250dad24bb0f9fc69551ffe11f",
    "research/math-fleet/workers/w58/no_two/NoTwoDegree.lean": "9c956d0e2250912a4fda0681ba1532b42c75f1e0",
    "research/math-fleet/workers/w58/no_two/VacancySymmetricBudget.lean": "7685a9e4ec5c26a6e59186ea5a40192e43663c58",
    "research/math-fleet/workers/w58/certificates/q5/CubeSatAxes.lean": "8279ea481b5c9816b6e7742ff9576cfcddf8fbbf",
    "research/math-fleet/workers/w58/certificates/no_two_disjoint/NoTwoIncidenceCNF.lean": "bc929cdd0939c4a149d31e5d13a674046002f00b",
    "research/math-fleet/workers/w58/certificates/no_two_disjoint/DualPrismCertificate.lean": "b1b5974026e01327a73c1c839a9f7753b8eb5863",
    "research/math-fleet/workers/w58/certificates/no_two_disjoint/DualPrismGraph.lean": "aa03a325d60b6c7b886cd7ac6127d73b1d011b55",
    "research/math-fleet/workers/w58/certificates/no_two_disjoint/DualPrismMask.lean": "7a6b1ddf4399570ba149d1a44565b8307c4ac5ac",
    "research/math-fleet/workers/w58/certificates/no_two_disjoint/DualPrismRelative.lean": "824ee05135279db4a2faee1a82894d20d9d8485c",
    "research/math-fleet/workers/w58/certificates/far_corner/BoundaryOrientation.lean": "3db926dee2e73d92b4c837b424c9af12783796ae",
    "research/math-fleet/workers/w58/no_two/OneRowClosure.lean": "43af40caea96ebfb9c9691b42368744611571113",
    "research/math-fleet/workers/w58/certificates/no_two_disjoint/LocalRup.lean": "012cca2929c0e9196ac566630fac310e40795322",
    "research/math-fleet/workers/w58/certificates/far_corner/FarCornerRup.lean": "ea035e00289384490f2d6e828057985f159c7013",
    "research/math-fleet/workers/w58/certificates/far_corner/FarCornerFive.lean": "69626b32092294120bcd040fe057e5f64ee37616",
}

REPLAY_PINS = {
    "research/lefttosolve/Erdos86.erdos_86/continuations/w58/vacancy_symmetric_walsh_budget.js": "4a37e1f3d76400d338a444b804ed9e93d9e8bfe8",
    "research/lefttosolve/Erdos86.erdos_86/continuations/w58/vacancy_symmetric_walsh_budget.json": "326e856e1df0325208307f33be73103c13a0181a"
}

BOOTSTRAP = {
    "research/math-fleet/workers/w58/verification_inputs/Erdos86.erdos_86.R2.lean":
        ("209a0b86384547bb6285d239afe6b11b314ab2cb", "OMAReductions/R_Erdos86_erdos_86_R2.lean"),
    "research/math-fleet/workers/w58/verification_inputs/CubeFaceBridge.lean":
        ("a6d1d1ed5ead2f66f7dc0d11310a0a0c587d3ede", "CubeFaceBridge.lean"),
}
PRIOR_ARTIFACTS = []


def save_json(name, value):
    (RESULTS / name).write_text(
        json.dumps(value, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def git_output(repository, *arguments):
    return subprocess.check_output(["git", "-C", str(repository), *arguments])


def git_blob(data):
    header = b"blob " + str(len(data)).encode("ascii") + b"\0"
    return hashlib.sha1(header + data).hexdigest()


def install_source(path, expected, destination):
    data = git_output(EVIDENCE, "cat-file", "blob", "HEAD:" + path)
    actual = git_blob(data)
    if actual != expected:
        raise ValueError(f"source blob mismatch for {path}: {actual}")
    target = FORMAL / destination
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(data)
    return {
        "repository_path": path,
        "compiled_path": destination,
        "git_blob": actual,
        "sha256": hashlib.sha256(data).hexdigest(),
        "bytes": len(data),
    }


def source_code(text):
    """Remove Lean comments and string literals before the placeholder scan."""
    output = []
    position = 0
    depth = 0
    quoted = False
    while position < len(text):
        pair = text[position:position + 2]
        if depth:
            if pair == "/-":
                depth += 1
                position += 2
            elif pair == "-/":
                depth -= 1
                position += 2
            else:
                position += 1
        elif quoted:
            if text[position] == "\\":
                position += 2
            elif text[position] == '"':
                quoted = False
                position += 1
            else:
                position += 1
        elif pair == "/-":
            depth = 1
            output.append(" ")
            position += 2
        elif pair == "--":
            newline = text.find("\n", position)
            position = len(text) if newline < 0 else newline
        elif text[position] == '"':
            quoted = True
            output.append(" ")
            position += 1
        else:
            output.append(text[position])
            position += 1
    return "".join(output)


def executable(name):
    path = shutil.which(name)
    if path is None:
        raise FileNotFoundError(f"executable unavailable: {name}")
    return path


def run_command(name, command):
    save_json(name + ".command.json", {"argv": command, "cwd": str(FORMAL)})
    start = time.monotonic()
    stdout_path = RESULTS / (name + ".stdout.log")
    stderr_path = RESULTS / (name + ".stderr.log")
    with stdout_path.open("wb") as stdout, stderr_path.open("wb") as stderr:
        try:
            process = subprocess.run(command, cwd=FORMAL, stdout=stdout, stderr=stderr)
            code = process.returncode
        except OSError as error:
            stderr.write((str(error) + "\n").encode("utf-8"))
            code = 127
    (RESULTS / (name + ".exit-status.txt")).write_text(str(code) + "\n", encoding="ascii")
    save_json(name + ".process.json", {
        "exit_status": code, "elapsed_seconds": time.monotonic() - start})
    for path in (stdout_path, stderr_path):
        sys.stdout.write(path.read_bytes().decode("utf-8", errors="replace"))
    sys.stdout.flush()
    return code


def prepare_sources():
    evidence_commit = git_output(EVIDENCE, "rev-parse", "HEAD").decode().strip()
    if evidence_commit != os.environ["GITHUB_SHA"]:
        raise ValueError("evidence checkout differs from the workflow commit")
    formal_commit = git_output(FORMAL, "rev-parse", "HEAD").decode().strip()
    if formal_commit != FORMAL_COMMIT:
        raise ValueError("formal-conjectures commit differs from the pin")
    if (FORMAL / "lean-toolchain").read_text(encoding="utf-8").strip() != TOOLCHAIN:
        raise ValueError("unexpected Lean toolchain")
    manifest = json.loads((FORMAL / "lake-manifest.json").read_text(encoding="utf-8"))
    mathlib = next(item for item in manifest["packages"] if item["name"] == "mathlib")
    if mathlib["rev"] != MATHLIB_COMMIT:
        raise ValueError("unexpected Mathlib revision")
    save_json("environment.json", {
        "verification_commit": evidence_commit,
        "formal_conjectures_commit": formal_commit,
        "mathlib_commit": MATHLIB_COMMIT,
        "toolchain": TOOLCHAIN,
        "platform": platform.platform(),
        "machine": platform.machine(),
        "python": sys.version,
        "root_verified": False,
    })
    records = []
    for path, (expected, destination) in BOOTSTRAP.items():
        records.append(install_source(path, expected, destination))
    modules = {}
    for path, expected in PINNED.items():
        name = pathlib.PurePosixPath(path).stem
        if name in modules:
            raise ValueError("duplicate local module name: " + name)
        records.append(install_source(path, expected, name + ".lean"))
        source = (FORMAL / (name + ".lean")).read_text(encoding="utf-8")
        if re.search(r"\b(?:sorry|admit|axiom)\b", source_code(source)):
            raise ValueError("placeholder or custom axiom token in " + name)
        modules[name] = source
    save_json("source-manifest.json", records)
    return modules


def verify_mathlib_checkout():
    actual = git_output(FORMAL / ".lake/packages/mathlib", "rev-parse", "HEAD").decode().strip()
    save_json("mathlib-checkout.json", {"actual_commit": actual, "expected_commit": MATHLIB_COMMIT})
    if actual != MATHLIB_COMMIT:
        raise ValueError("actual Mathlib checkout differs from the pin")


def cache():
    prepare_sources()
    # With no filename filter this retrieves the umbrella Mathlib cache too.
    code = run_command("MathlibCache", [executable("lake"), "exe", "cache", "get"])
    if code == 0:
        verify_mathlib_checkout()
    return code


def audit_axioms(name, source):
    stdout = (RESULTS / (name + ".stdout.log")).read_text(encoding="utf-8")
    declarations = {}
    for declaration, raw in re.findall(
            r"'([^']+)' depends on axioms: \[([^\]]*)\]", stdout):
        declarations[declaration] = [item.strip() for item in raw.split(",") if item.strip()]
    for declaration in re.findall(r"'([^']+)' does not depend on any axioms", stdout):
        declarations[declaration] = []
    expected = sum(line.startswith("#print axioms ") for line in source.splitlines())
    if not expected or len(declarations) != expected:
        raise ValueError(f"missing axiom output for {name}: expected {expected}")
    if any(set(axioms) - ALLOWED_AXIOMS for axioms in declarations.values()):
        raise ValueError("unapproved axiom in " + name)
    return declarations


def replay_walsh():
    sources = {}
    for path, expected in REPLAY_PINS.items():
        data = git_output(EVIDENCE, "cat-file", "blob", "HEAD:" + path)
        if git_blob(data) != expected:
            raise ValueError("replay source mismatch: " + path)
        sources[path] = {"git_blob": expected, "sha256": hashlib.sha256(data).hexdigest(),
                         "bytes": len(data)}
    source = next(path for path in REPLAY_PINS if path.endswith(".js"))
    expected = next(path for path in REPLAY_PINS if path.endswith(".json"))
    code = run_command("VacancySymmetricWalshReplay", [executable("node"), str(EVIDENCE / source)])
    actual = (RESULTS / "VacancySymmetricWalshReplay.stdout.log").read_bytes()
    want = git_output(EVIDENCE, "cat-file", "blob", "HEAD:" + expected)
    equal = actual.replace(b"\r\n", b"\n") == want.replace(b"\r\n", b"\n")
    save_json("vacancy-symmetric-walsh-replay.json", {
        "source_pins": sources, "exit_status": code, "stdout_matches": equal,
        "actual_sha256": hashlib.sha256(actual).hexdigest(),
        "expected_sha256": hashlib.sha256(want).hexdigest(),
    })
    return code == 0 and equal


def check():
    modules = prepare_sources()
    replay_ok = replay_walsh()
    verify_mathlib_checkout()
    lake = executable("lake")
    output = FORMAL / ".lake/build/lib/lean"
    (output / "OMAReductions").mkdir(parents=True, exist_ok=True)
    for name in [*modules, "CubeFaceBridge", "OMAReductions/R_Erdos86_erdos_86_R2"]:
        (output / (name + ".olean")).unlink(missing_ok=True)
    failed = run_command("LeanVersion", [executable("lean"), "--version"]) != 0 or not replay_ok
    version = (RESULTS / "LeanVersion.stdout.log").read_text(encoding="utf-8")
    if "version 4.33.1" not in version:
        raise ValueError("reported Lean version differs from the pin")
    bootstrap_commands = [
        ("OfficialStatement", [lake, "build", "FormalConjectures.ErdosProblems.«86»"]),
        ("UpstreamReduction", [lake, "env", "lean", "-o",
         str(output / "OMAReductions/R_Erdos86_erdos_86_R2.olean"),
         "OMAReductions/R_Erdos86_erdos_86_R2.lean"]),
        ("CubeFaceBridge", [lake, "env", "lean", "-o",
         str(output / "CubeFaceBridge.olean"), "CubeFaceBridge.lean"]),
    ]
    bootstrap_outputs = {
        "UpstreamReduction": output / "OMAReductions/R_Erdos86_erdos_86_R2.olean",
        "CubeFaceBridge": output / "CubeFaceBridge.olean",
    }
    for name, command in bootstrap_commands:
        if run_command(name, command) != 0:
            failed = True
            if name in bootstrap_outputs:
                bootstrap_outputs[name].unlink(missing_ok=True)
    imports = {}
    dependencies = {}
    for name, source in modules.items():
        imports[name] = {item for line in source.splitlines() if line.startswith("import ")
                         for item in line.split()[1:]}
        dependencies[name] = sorted(imports[name] & modules.keys())
    order = list(graphlib.TopologicalSorter(dependencies).static_order())
    save_json("module-order.json", order)
    reports = {}
    statuses = {}
    local_modules = set(modules) | {"CubeFaceBridge"}
    for name in order:
        missing = sorted(item for item in imports[name] & local_modules
                         if not (output / (item + ".olean")).exists())
        if missing:
            statuses[name] = {"status": "blocked", "missing_prerequisites": missing}
            save_json(name + ".blocked.json", statuses[name])
            failed = True
            save_json("module-status.json", statuses)
            save_json("audited-axioms.json", reports)
            continue
        command = [lake, "env", "lean", "-DwarningAsError=true", "-o",
                   str(output / (name + ".olean")), name + ".lean"]
        code = run_command(name, command)
        statuses[name] = {"status": "compiled", "exit_status": code}
        if code:
            (output / (name + ".olean")).unlink(missing_ok=True)
            failed = True
            save_json("module-status.json", statuses)
            save_json("audited-axioms.json", reports)
            continue
        generated = output / (name + ".olean")
        if not generated.is_file() or generated.stat().st_size == 0:
            statuses[name]["status"] = "missing_compiled_output"
            generated.unlink(missing_ok=True)
            failed = True
            save_json("module-status.json", statuses)
            save_json("audited-axioms.json", reports)
            continue
        try:
            reports[name] = audit_axioms(name, modules[name])
            statuses[name]["axiom_audit"] = "passed"
        except ValueError as error:
            statuses[name]["axiom_audit"] = "failed"
            statuses[name]["error"] = str(error)
            (output / (name + ".olean")).unlink(missing_ok=True)
            failed = True
        save_json("module-status.json", statuses)
        save_json("audited-axioms.json", reports)
    save_json("module-status.json", statuses)
    save_json("audited-axioms.json", reports)
    return int(failed)


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, stream, code, message, headers, new_url):
        return None


def recover():
    failures = []
    for run, artifact, commit, expected in PRIOR_ARTIFACTS:
        try:
            url = f"https://api.github.com/repos/tharunekam/math-work/actions/artifacts/{artifact}/zip"
            request = urllib.request.Request(url, headers={
                "Authorization": "Bearer " + os.environ["GH_TOKEN"],
                "Accept": "application/vnd.github+json"})
            opener = urllib.request.build_opener(NoRedirect)
            try:
                with opener.open(request, timeout=60) as response:
                    archive = response.read()
            except urllib.error.HTTPError as error:
                if error.code not in (301, 302, 303, 307, 308):
                    raise
                location = error.headers["Location"]
                if not location.startswith("https://"):
                    raise ValueError("artifact redirect must use HTTPS")
                # The token is used only on the GitHub API request.
                with urllib.request.urlopen(location, timeout=60) as response:
                    archive = response.read()
            digest = hashlib.sha256(archive).hexdigest()
            if digest != expected:
                raise ValueError("artifact checksum mismatch")
            members = {}
            with zipfile.ZipFile(io.BytesIO(archive)) as source:
                for info in source.infolist():
                    if info.is_dir():
                        continue
                    data = source.read(info)
                    members[info.filename] = content_record(data)
            receipt = {"run_id": run, "artifact_id": artifact,
                       "verification_commit": commit,
                       "archive_sha256": digest, "members": members}
            save_json(f"prior-run-{run}.json", receipt)
            print("W58_PRIOR_RECEIPT_BEGIN", flush=True)
            print(json.dumps(receipt, ensure_ascii=False, sort_keys=True), flush=True)
            print("W58_PRIOR_RECEIPT_END", flush=True)
        except Exception as error:
            failures.append({"run_id": run, "artifact_id": artifact,
                             "error": type(error).__name__ + ": " + str(error)})
    save_json("prior-recovery-status.json", {"errors": failures})
    return int(bool(failures))


def content_record(data):
    result = {"sha256": hashlib.sha256(data).hexdigest(), "bytes": len(data)}
    try:
        result["utf8"] = data.decode("utf-8")
    except UnicodeDecodeError:
        result["base64"] = base64.b64encode(data).decode("ascii")
    return result


def receipt():
    members = {}
    for path in sorted(RESULTS.iterdir()):
        if path.is_file() and not path.name.startswith("prior-run-") and path.name != "complete-current-receipt.json":
            members[path.name] = content_record(path.read_bytes())
    value = {
        "run_id": int(os.environ["GITHUB_RUN_ID"]),
        "run_attempt": int(os.environ["GITHUB_RUN_ATTEMPT"]),
        "verification_commit": os.environ["GITHUB_SHA"],
        "root_verified": False,
        "members": members,
    }
    save_json("complete-current-receipt.json", value)
    print("W58_CURRENT_RECEIPT_BEGIN", flush=True)
    print(json.dumps(value, ensure_ascii=False, sort_keys=True), flush=True)
    print("W58_CURRENT_RECEIPT_END", flush=True)
    return 0


if __name__ == "__main__":
    actions = {"cache": cache, "check": check, "recover": recover, "receipt": receipt}
    if len(sys.argv) != 2 or sys.argv[1] not in actions:
        raise SystemExit("expected one of cache, check, recover, receipt")
    raise SystemExit(actions[sys.argv[1]]())
