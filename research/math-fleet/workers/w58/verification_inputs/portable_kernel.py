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
    "research/math-fleet/workers/w58/unique_sink/CubeBranchOutmap.lean": "e65c5ebb29a842ef232218e2d48a6c72a659d529",
    "research/math-fleet/workers/w58/unique_sink/CubeBranchSinkBridge.lean": "f21d0c91d64b12baebfe5f2da400c02932909aee",
    "research/math-fleet/workers/w58/unique_sink/CyclicBranchBits.lean": "c3d7b91d99c3d76dbb544f40692b2656b624399e",
    "research/math-fleet/workers/w58/unique_sink/CyclicBranchParity.lean": "9bbdf91bc3039eb0cb54e9e866b1077132790ae8",
    "research/math-fleet/workers/w58/unique_sink/EscapeTranscripts.lean": "140cafb4eea73514970758514923239f8d7b62fd",
    "research/math-fleet/workers/w58/unique_sink/FoldedDrift.lean": "74cbca7f8c47d6e1e95419822e87bf903933ad06",
    "research/math-fleet/workers/w58/unique_sink/FoldedTranscripts.lean": "44dc41be1bc581ffaca5cff7cfb3a50e88b7766e",
    "research/math-fleet/workers/w58/unique_sink/SharpSinkGraphs.lean": "6d56b2fc338f6514efc508763f16fcf80218ecdc",
    "research/math-fleet/workers/w58/unique_sink/SignedBlocks.lean": "fdaf52fb308ac8eb0610aa69a2bb58ac096ebe53",
    "research/math-fleet/workers/w58/unique_sink/SinkBinomial.lean": "1a60b1e901e8b9f0e7da15b2d25f2e55f12b912f",
    "research/math-fleet/workers/w58/unique_sink/SinkFaces.lean": "0e02fa9052dad7db25d73bb68f0d90b4e60447b8",
    "research/math-fleet/workers/w58/unique_sink/SinkGraphBridge.lean": "622f8a0ba19911c573757eba77fe8ab6588b64df",
    "research/math-fleet/workers/w58/unique_sink/SinkGraphExtremum.lean": "7a42a4d5003199bbd7a3fcc19e749f6bc6b52f51",
    "research/math-fleet/workers/w58/unique_sink/SinkOutmap.lean": "b71f17b875f24dd0f29b1664c13ce8dbac0e550f",
    "research/math-fleet/workers/w58/unique_sink/SinkPerturb.lean": "d669cb9f2b05347a2de6ab216c450e238b8302ad",
    "research/math-fleet/workers/w58/unique_sink/WeightedFoldedWalk.lean": "c7c77edc02eb2252eb35087bad43fece65af5d88",
    "research/math-fleet/workers/w58/unique_sink/WeightedSinkAttainment.lean": "9ac7d7c042dd74b9a8799459ffdd2a0eaafbb78d",
    "research/math-fleet/workers/w58/unique_sink/WeightedSinkProfile.lean": "daf3ad0c79ff740ad14a520af67a2d6a138ac2f1",
    "research/math-fleet/workers/w58/certificates/no_two_disjoint/FaceLocalization.lean": "3ddfc1aacde219bf183605709399ee0f08a7ea33",
    "research/math-fleet/workers/w58/certificates/no_two_disjoint/FaceDirection.lean": "45516ddfb7d7de79e2fdbf5194061c7633a8014e",
    "research/math-fleet/workers/w58/certificates/no_two_disjoint/SharpFaceLocalization.lean": "4ac2de39f2581846f4fa96957af1aef01b13c870",
    "research/math-fleet/workers/w58/certificates/no_two_disjoint/CoordinateFaceGraph.lean": "587935d5a77604d14750e0a96b3e9324d82208f4",
    "research/math-fleet/workers/w58/certificates/no_two_disjoint/CoordinateFaceEdges.lean": "446136c9cb8fa416c34a7f316d8623ecb674c8c7",
    "research/math-fleet/workers/w58/unique_sink/SignedFiberScores.lean": "9f71cc9995a16686bc60a73675ea5fe41f17a438",
    "research/math-fleet/workers/w58/certificates/q5/CubeSatAxes.lean": "8279ea481b5c9816b6e7742ff9576cfcddf8fbbf",
    "research/math-fleet/workers/w58/certificates/no_two_disjoint/NoTwoIncidenceCNF.lean": "bc929cdd0939c4a149d31e5d13a674046002f00b",
    "research/math-fleet/workers/w58/certificates/no_two_disjoint/DualPrismCertificate.lean": "b1b5974026e01327a73c1c839a9f7753b8eb5863",
    "research/math-fleet/workers/w58/certificates/no_two_disjoint/DualPrismGraph.lean": "dc55491627fc6471c1a71e9b1633f9c50fa9b840",
    "research/math-fleet/workers/w58/certificates/no_two_disjoint/DualPrismMask.lean": "71d3a16ce2ee6c993e33dcfd151fb7cff2b63d11",
    "research/math-fleet/workers/w58/certificates/no_two_disjoint/DualPrismRelative.lean": "cd4e2f8a22ad1c88b4b722367aa32e68fd45d83e",
    "research/math-fleet/workers/w58/certificates/no_two_disjoint/DualPrismLayer.lean": "b7989426df0c1870b3e5b4a198d58db7153af230",
    "research/math-fleet/workers/w58/certificates/no_two_disjoint/DualPrismStars.lean": "a2c0b21f76afd1ab3fa8f4a0921963d836be583f",
    "research/math-fleet/workers/w58/certificates/no_two_disjoint/FourFacetGeometry.lean": "4d77d54440087e3314fb3d40582ea00814c0abd6",
    "research/math-fleet/workers/w58/certificates/no_two_disjoint/CoordinateThree.lean": "25762b6115cc1beb1f9ef2acdc728f71b6c6fb25",
    "research/math-fleet/workers/w58/certificates/no_two_disjoint/CoordinatePrisms.lean": "adc355836b893368ed206011ed808f910fc43deb",
    "research/math-fleet/workers/w58/certificates/no_two_disjoint/CoordinateFour.lean": "7e2d9f6f46c3d9f9011b2e27c7d7d50c2b5d25dc",
    "research/math-fleet/workers/w58/certificates/no_two_disjoint/CommonEmptyDirection.lean": "a93d9bcd8ce31920604164d9f9aa1f50ab59e29f",
    "research/math-fleet/workers/w58/no_two/EmptySquareRungs.lean": "31ab4b639ce00b250dad24bb0f9fc69551ffe11f",
    "research/math-fleet/workers/w58/no_two/NoTwoDegree.lean": "9c956d0e2250912a4fda0681ba1532b42c75f1e0",
    "research/math-fleet/workers/w58/no_two/WeightedParallelRows.lean": "bb7f92a0f0737290071ec7b2d3a7d10f36703814",
    "research/math-fleet/workers/w58/no_two/ParallelRowVariance.lean": "daa40e0bd596abaf123442179533a2d6740ebe31"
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


def check():
    modules = prepare_sources()
    verify_mathlib_checkout()
    lake = executable("lake")
    output = FORMAL / ".lake/build/lib/lean"
    (output / "OMAReductions").mkdir(parents=True, exist_ok=True)
    for name in [*modules, "CubeFaceBridge", "OMAReductions/R_Erdos86_erdos_86_R2"]:
        (output / (name + ".olean")).unlink(missing_ok=True)
    failed = run_command("LeanVersion", [executable("lean"), "--version"]) != 0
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
