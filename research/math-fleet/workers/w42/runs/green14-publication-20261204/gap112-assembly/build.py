"""Build the supplemental gap-112 Lean theorem using one common ancestor build."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import runpy
import secrets
import shutil
import subprocess
import tarfile
import time


ROOT = Path(os.environ.get("GITHUB_WORKSPACE", ".")).resolve()
FORMAL = ROOT / "formal"
PACKET = Path(__file__).resolve().parent
OUT = ROOT / "output"
RUN = os.environ.get("GITHUB_RUN_ID")
ATTEMPT = os.environ.get("GITHUB_RUN_ATTEMPT")
HEAD = os.environ.get("GITHUB_SHA")
COMPILER_SHA = "e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550"
SUPPORT_ROOT = ROOT / "support/cleanup/mo387302-checker-refresh-20261204"
SHARDS = 8


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for part in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(part)
    return h.hexdigest()


def save(path, obj):
    path.write_text(json.dumps(obj, indent=2, sort_keys=True) + "\n")


def read(path):
    return json.loads(path.read_bytes())


def run(argv, label, timeout):
    start = time.monotonic()
    print("Running", label, flush=True)
    record = {"argv": list(map(str, argv)), "cwd": str(FORMAL), "timeout_seconds": timeout}
    try:
        with (OUT / (label + ".stdout")).open("wb") as stdout, (OUT / (label + ".stderr")).open("wb") as stderr:
            result = subprocess.run(argv, cwd=FORMAL, stdout=stdout, stderr=stderr,
                                    stdin=subprocess.DEVNULL, timeout=timeout)
        record["exit_code"] = result.returncode
        check(result.returncode == 0, label + " failed")
    finally:
        record["seconds"] = round(time.monotonic() - start, 3)
        save(OUT / (label + ".invocation.json"), record)


def runtime(request):
    helper = SUPPORT_ROOT / "verify.py"
    check(sha(helper) == request["support_driver_sha256"], "Unexpected support driver")
    snapshot = runpy.run_path(str(helper))["runtime_snapshot"]
    installer = SUPPORT_ROOT / "inputs/runtime/elan-init.sh"
    check(sha(installer) == request["runtime"]["elan_installer_sha256"], "Installer checksum mismatch")
    check((FORMAL / "lean-toolchain").read_text().strip() == request["runtime"]["lean_toolchain"], "Toolchain mismatch")
    check(sha(FORMAL / "lake-manifest.json") == request["runtime"]["lake_manifest_sha256"], "Unexpected Lake lockfile")
    os.environ["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + os.environ["PATH"]
    run(["sh", installer, "-y", "--no-modify-path", "--default-toolchain", "none"], "elan-install", 480)
    run(["elan", "toolchain", "install", request["runtime"]["lean_toolchain"]], "lean-install", 540)
    run(["lake", "exe", "cache", "get"], "cache", 1200)
    compiler = Path(subprocess.check_output(["elan", "which", "lean"], cwd=FORMAL, text=True).strip())
    version = subprocess.check_output([compiler, "--version"], cwd=FORMAL, text=True).strip()
    check(sha(compiler) == COMPILER_SHA and request["runtime"]["lean_compiler_commit"] in version, "Compiler mismatch")
    identity = snapshot(FORMAL, request)
    save(OUT / "runtime.json", {"version": version, "binary_sha256": COMPILER_SHA, **identity})
    return snapshot


def groups(manifest):
    leaves = [r for r in manifest["modules"] if r["original_path"].startswith("proofs/")]
    def size(row):
        return FORMAL.joinpath(*row["module"].split(".")).with_suffix(".lean").stat().st_size
    bins = [[] for _ in range(SHARDS)]
    loads = [0] * SHARDS
    for row in sorted(leaves, key=lambda r: (-size(r), r["original_receipt"])):
        index = min(range(SHARDS), key=lambda i: (loads[i], i))
        bins[index].append(row)
        loads[index] += size(row)
    check(len(leaves) == 56 and all(bins), "Unexpected leaf inventory")
    return bins


def pack(paths, name, extra):
    location = OUT / (name + ".tar.gz")
    records = {}
    with tarfile.open(location, "w:gz", compresslevel=3) as bundle:
        for path in sorted(set(paths)):
            check(path.is_file() and not path.is_symlink(), "Invalid pack member")
            relative = str(path.relative_to(FORMAL))
            records[relative] = sha(path)
            bundle.add(path, arcname=relative, recursive=False)
    save(OUT / (name + ".json"), {"run": RUN, "attempt": ATTEMPT, "head": HEAD,
                                  "archive_sha256": sha(location), "files": records, **extra})


def unpack(folder, name, allowed, expected_base=None):
    desc = read(folder / (name + ".json"))
    archive = folder / (name + ".tar.gz")
    check((desc["run"], desc["head"]) == (RUN, HEAD)
          and 1 <= int(desc["attempt"]) <= int(ATTEMPT), "Build lineage mismatch")
    check(sha(archive) == desc["archive_sha256"], "Build artifact checksum mismatch")
    if expected_base is not None:
        check(desc["base_sha256"] == expected_base, "Leaf build used different ancestor objects")
    with tarfile.open(archive, "r:gz") as bundle:
        members = bundle.getmembers()
        check(len(members) == len(desc["files"]) == len({m.name for m in members}), "Artifact inventory differs")
        for member in members:
            relative = Path(member.name)
            check(member.isfile() and not relative.is_absolute() and ".." not in relative.parts
                  and allowed(member.name) and member.name in desc["files"], "Invalid member " + member.name)
            target = FORMAL / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            with bundle.extractfile(member) as source, target.open("wb") as output:
                shutil.copyfileobj(source, output)
            check(sha(target) == desc["files"][member.name], "Extracted digest differs")
    return desc


def base_member(name):
    return (name in {"lakefile.toml", "Green14Gap112.lean", "source-manifest.json"}
            or name.startswith(("OMAReductions/", "Green14Leaves/", ".lake/build/lib/lean/")))


def prepare(request, manifest):
    spec = importlib.util.spec_from_file_location("gap112_assemble", PACKET / "assemble.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    run_dir = PACKET.parent
    graph = read(run_dir / "recovery-graph/recovery-dag.json")
    archive = ROOT / "archive" / request["source_archive"]["path"]
    for repo, expected in [(ROOT / "archive", request["source_archive"]["commit"]),
                           (ROOT / "canonical", request["checker_commit"])]:
        check(subprocess.check_output(["git", "-C", repo, "rev-parse", "HEAD"], text=True).strip() == expected,
              "Wrong source checkout")
    module.assemble(archive, ROOT / "canonical", graph, request, FORMAL)
    check(read(FORMAL / "source-manifest.json") == manifest, "Reconstructed source inventory differs")
    check((FORMAL / "Green14Gap112.lean").read_bytes() == (PACKET / "Green14Gap112.lean").read_bytes(),
          "Linked theorem source differs")
    config = FORMAL / "lakefile.toml"
    with config.open("a") as file:
        file.write('\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\n'
                   'leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
    reducers = [r["module"] for r in manifest["modules"] if r["original_path"].startswith("reductions/")]
    # Request up to three reduction targets in each Lake invocation.
    for start in range(0, len(reducers), 3):
        run(["lake", "build", *reducers[start:start+3]], "reductions-" + str(start), 1800)
    files = [config, FORMAL / "source-manifest.json", FORMAL / "Green14Gap112.lean"]
    for loc in ["OMAReductions", "Green14Leaves", ".lake/build/lib/lean"]:
        files.extend(p for p in (FORMAL / loc).rglob("*") if p.is_file())
    for mod in reducers:
        check(FORMAL.joinpath(".lake/build/lib/lean", *mod.split(".")).with_suffix(".olean").is_file(),
              "Expected reduction module is missing")
    pack(files, "base", {"final_target": manifest["final_target"], "compiler_sha256": COMPILER_SHA})


def compile_leaves(manifest, index):
    base = unpack(ROOT / "base", "base", base_member)
    check(read(FORMAL / "source-manifest.json") == manifest, "Shard source inventory differs")
    leaf_dir = FORMAL / ".lake/build/lib/lean/Green14Leaves"
    leaf_dir.mkdir(parents=True, exist_ok=True)
    check(not any(leaf_dir.iterdir()), "Unexpected precompiled leaf")
    items = groups(manifest)[index]
    for row in items:
        case = row["module"].split(".")[-1]
        path = Path("Green14Leaves") / (case + ".lean")
        check(sha(FORMAL / path) == row["module_source_sha256"], "Leaf source changed")
        run(["lake", "env", "lean", "-o", leaf_dir / (case + ".olean"), str(path)], case, 2100)
        check((leaf_dir / (case + ".olean")).stat().st_size > 0, "Compiled leaf missing")
    emitted = list(leaf_dir.rglob("*"))
    pack([p for p in emitted if p.is_file()], "leaves-" + str(index),
         {"base_sha256": base["archive_sha256"], "shard": index,
          "receipts": [r["original_receipt"] for r in items]})


def link(manifest):
    base = unpack(ROOT / "base", "base", base_member)
    check(read(FORMAL / "source-manifest.json") == manifest, "Assembly inventory differs")
    all_groups = groups(manifest)
    shard_artifacts = []
    for index, items in enumerate(all_groups):
        name = "leaves-" + str(index)
        reports = list((ROOT / "leaf-artifacts").glob("*/" + name + ".json"))
        check(len(reports) == 1, "Missing or duplicate shard " + str(index))
        stems = {".lake/build/lib/lean/" + r["module"].replace(".", "/") for r in items}
        allow = lambda s: any(s == stem + ext for stem in stems
                              for ext in (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig"))
        shard = unpack(reports[0].parent, name, allow, expected_base=base["archive_sha256"])
        check(shard["shard"] == index and shard["receipts"] == [r["original_receipt"] for r in items],
              "Wrong leaf group")
        check(all(stem + ".olean" in shard["files"] for stem in stems), "Missing compiled leaf")
        shard_artifacts.append({"shard": index, "attempt": shard["attempt"],
                                "archive_sha256": shard["archive_sha256"], "receipts": shard["receipts"]})
    check(sha(FORMAL / "Green14Gap112.lean") == manifest["assembly_sha256"], "Wrong final Lean source")
    object_path = FORMAL / ".lake/build/lib/lean/Green14Gap112.olean"
    run(["lake", "env", "lean", "-o", object_path, "Green14Gap112.lean"], "link", 1800)
    run(["lake", "env", "leanchecker", "Green14Gap112"], "replay-final-module", 900)
    nonce = "GAP112_" + secrets.token_hex(16)
    audit = FORMAL / "Green14Gap112Audit.lean"
    audit.write_text("import Green14Gap112\nexample : _root_." + manifest["final_target"]
                     + ' := _root_.OMA.Green14Gap112\n#print "' + nonce
                     + '"\n#print axioms _root_.OMA.Green14Gap112\n')
    run(["lake", "env", "lean", "--json", str(audit.name)], "final-theorem", 1800)
    messages = [json.loads(s) for s in (OUT / "final-theorem.stdout").read_text().splitlines() if s.strip()]
    check(not any(r.get("severity") == "error" for r in messages), "Lean reported an error")
    def at(message, line):
        pos = message.get("pos", {})
        return (message.get("fileName") == audit.name and message.get("severity") == "information"
                and not message.get("caption") and pos.get("line") == line and pos.get("column") == 0)
    marks = [i for i, msg in enumerate(messages) if at(msg, 3) and msg.get("data") == nonce]
    check(len(marks) == 1, "Final audit nonce missing")
    reports = [msg for msg in messages[marks[0]+1:] if re.search(r"depends? on (any )?axioms", msg.get("data", ""))]
    check(len(reports) == 1 and at(reports[0], 4), "Final axiom report has the wrong origin")
    match = re.fullmatch(r"'OMA\.Green14Gap112' depends on axioms:\s*\[([^\]]*)\]", reports[0]["data"].strip())
    check(match is not None, "Final axiom report missing")
    axioms = sorted(x.strip() for x in match.group(1).split(",") if x.strip())
    check(set(axioms) == {"propext", "Classical.choice", "Quot.sound"}, "Unexpected final axioms")
    pack([object_path, FORMAL / "Green14Gap112.lean", audit, FORMAL / "source-manifest.json"],
         "linked-theorem", {"base_sha256": base["archive_sha256"], "shard_artifacts": shard_artifacts})
    save(OUT / "assembly-verdict.json",
         {"verdict": "Lean kernel accepted supplemental modular assembly", "target": manifest["final_target"],
          "theorem": manifest["final_theorem"], "source_sha256": manifest["assembly_sha256"],
          "leaf_theorems": 56, "applied_reductions": 19, "axioms": axioms, "audit_nonce": nonce,
          "official_batch_verdict": False, "run": RUN, "attempt": ATTEMPT, "head": HEAD,
          "compiler_sha256": COMPILER_SHA, "assembly_olean_sha256": sha(object_path),
          "kernel_replay_exit": 0, "base_artifact_sha256": base["archive_sha256"],
          "shard_artifacts": shard_artifacts, "linked_theorem_sha256": sha(OUT / "linked-theorem.tar.gz")})


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("command", choices=("prepare", "leaves", "link"))
    parser.add_argument("--shard", type=int, choices=range(SHARDS))
    options = parser.parse_args()
    OUT.mkdir()
    request = read(PACKET.parent / "wave4-recheck/request.json")
    manifest = read(PACKET / "source-manifest.json")
    check(HEAD and ATTEMPT and RUN, "Missing workflow identity")
    snapshot = runtime(request)
    if options.command == "prepare":
        prepare(request, manifest)
    elif options.command == "leaves":
        check(options.shard is not None, "Missing shard")
        compile_leaves(manifest, options.shard)
    else:
        link(manifest)
    check(snapshot(FORMAL, request) == {k: v for k, v in read(OUT / "runtime.json").items()
                                        if k not in {"version", "binary_sha256"}}, "Runtime changed")
