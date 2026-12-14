#!/usr/bin/env python3
"""Bounded, explicitly conditional root-right D2 search on an audited frontier.

Session sess-20261214-0605-46fb. This controller preserves the unchanged
W9061604 search inputs, session82f0 square engine, session46fb adaptive
driver, and independent Fraction checkers with their original credits.
It never claims a full D2 proof or writes upstream. Activation belongs
to the owning session. This new controller requires hosted validation.
"""
from pathlib import Path, PurePosixPath
from datetime import datetime, timezone
import argparse
import gzip
import hashlib
import importlib.util
import io
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tarfile
import time

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
PUBLISHER_SHA = "f76689f57a799c2ee1a3c1e9a8db2ac206ef5871cb0463802dfb9c3b1c9127d1"
if hashlib.sha256((HERE / "remote_publish.py").read_bytes()).hexdigest() != PUBLISHER_SHA:
    raise RuntimeError("reviewed publisher source changed")
sys.path.insert(0, str(HERE))
from remote_publish import git, publish, PREFIX, SESSION, BRANCH, REPO

SOURCE = "5dc0757d57264c3de290a5d5d418a75d24dd82c7"
MAIN_SOURCE = "a6d9daa99de5af087e54d3150554a22c61f1f648"
MATRIX = "independent/exact-sos/verify_d2_sos.py"
VECTOR = "independent/solver-review/verify_frontier.py"
SEED = "independent/exact-sos/recovered-root/right-seed.json"
PARENT = "independent/exact-sos/recovered-root/node-00001.json"
GENERATOR = "independent/solver-review/adaptive_frontier.py"
PINS = {
    "search/sos/recursive_complete.py": "54db52632c46cde49c7cc4cd5e729f005141def4f8e9fa8ec4dd9228dcfccd30",
    "search/sos/recursive_sos.py": "795b74c01cd0bf885df63aed677c666ad28a65641aea389c83b3603a26b24d3d",
    "search/sos/complete_candidates.py": "c6f49ee0a0f6f31ecacd137bc56384a8d1e5f1e03a157d5febb0a8fb38862189",
    "inputs/rlt_search.py": "a959a8f0627ba3bd288ecb40dd63a62677b0940dfe7034a60b01c0576cf5445c",
    "inputs/verify.py": "28293ba0138b4609f4ba11358f3fc7457cfc444d990814feb2840e24f4fc3667",
    "inputs/verify_rlt.py": "e3d42151539e638de3d6ddcea6cece0910b5d2653defd96c466d82d9e4b92cc8",
    "inputs/manifest.json": "ee129482cbd617c800a1be0b218c64dee51275e28d44d54e3ece442801eac028",
    GENERATOR: "92af8e14914b4bdfe42567ef3deb3dae3e0ccfbf07cae4183f843570cb2faf6b",
    "independent/solver-review/adaptive_squares.py": "e53e70706670ed925f2e11ad2f718c40e92a2d2c33ad375dab1ef2d398039cbd",
    VECTOR: "f3ec73bfbf2d88eed53cbb5aa68806dc53eaaa12f66db4b3609be44fe8a35ab8",
    MATRIX: "2f126b2be3d590a544f4080c63866a77f21fd2a4a42039fbc93e94005c40bb9a",
    SEED: "5339d17dc83b26806e03af549bdcfceaf42011f3d852786e0fc76862f2bf909c",
    PARENT: "83681b821aeaa80afb8aca4cbb9a43d2f9c5de678af4476b8fa1437d2055fa60",
}
MAIN_FILES = tuple(list(PINS)[:5])
GENERATOR_FILES = MAIN_FILES + (GENERATOR, "independent/solver-review/adaptive_squares.py")
RULE = {"base_rounds": 24, "max_rounds": 36, "extension_threshold": "201/5000",
        "batch_size": 6, "square_scales": [1, 2, 3, 4, 6, 8]}
ROOT_SPLIT = [[0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1], "1/2"]
RIGHT_PATH = [[[-x for x in ROOT_SPLIT[0]], "-1/2"]]
NODE_NAME = re.compile(r"(leaf|node)-([0-9]{5,})\.json\Z")
SCOPE_FALSE = {"complete_D2_proof": False, "lean_acceptance": False,
               "registered_root_proved": False, "oriented_domain_covered": False}
MAX_ARCHIVE_BYTES = 1024 * 1024 * 1024


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def utc():
    return datetime.now(timezone.utc).isoformat()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False)


def unique_pairs(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "duplicate JSON key")
        result[key] = value
    return result


def reject_constant(value):
    raise ValueError("non-finite JSON constant: " + value)


def decode(raw):
    return json.loads(raw, object_pairs_hook=unique_pairs, parse_constant=reject_constant)


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    require(not path.exists(), "refusing to overwrite owned output: " + path.name)
    path.write_text(json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + "\n")


def run(command, cwd, env=None, timeout=600):
    p = subprocess.run([str(x) for x in command], cwd=cwd, env=env,
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout)
    require(p.returncode == 0, "command failed: " + repr([str(x) for x in command[:3]])
            + " " + p.stderr.decode(errors="replace")[-2000:])
    return p.stdout


def git_bytes(repo, head, relative):
    return git(repo, "show", head + ":" + relative).stdout


def archive_files(entries, destination):
    require(not destination.exists(), "archive output already exists")
    with destination.open("wb") as stream:
        with gzip.GzipFile(fileobj=stream, mode="wb", filename="", mtime=0) as compressed:
            with tarfile.open(fileobj=compressed, mode="w") as archive:
                for name, data in sorted(entries):
                    item = tarfile.TarInfo(name)
                    item.size = len(data)
                    item.mode = 0o644
                    item.mtime = item.uid = item.gid = 0
                    item.uname = item.gname = ""
                    archive.addfile(item, io.BytesIO(data))


def archive_directory(directory, destination):
    entries = []
    if directory.exists():
        for path in sorted(directory.rglob("*")):
            require(not path.is_symlink(), "symlink in owned output")
            if path.is_file():
                entries.append((str(PurePosixPath(directory.name, *path.relative_to(directory).parts)),
                                path.read_bytes()))
    archive_files(entries, destination)


def extract_snapshot(raw, destination, block):
    require(not destination.exists(), "snapshot extraction destination already exists")
    destination.mkdir(parents=True)
    expected_root = "block-" + str(block) + "-snapshot"
    seen = set()
    total = 0
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz") as archive:
        for member in archive:
            path = PurePosixPath(member.name)
            require(member.isfile() and len(path.parts) == 2 and path.parts[0] == expected_root,
                    "unexpected snapshot archive member")
            name = path.parts[1]
            require(name == "snapshot.json" or NODE_NAME.fullmatch(name), "snapshot member filename")
            require(name not in seen and len(seen) < 10000, "duplicate/excess snapshot member")
            require(0 <= member.size <= MAX_ARCHIVE_BYTES, "snapshot member size")
            total += member.size
            require(total <= MAX_ARCHIVE_BYTES, "snapshot expansion limit")
            seen.add(name)
            stream = archive.extractfile(member)
            require(stream is not None, "missing archive member stream")
            data = stream.read(member.size + 1)
            require(len(data) == member.size, "archive member byte count mismatch")
            (destination / name).write_bytes(data)
    require("snapshot.json" in seen, "snapshot manifest missing")
    return destination / "snapshot.json"


def checkpoint(repo, main_run):
    git(repo, "fetch", "--no-tags", "origin", "refs/heads/" + BRANCH)
    head = git(repo, "rev-parse", "FETCH_HEAD").stdout.decode().strip()
    prefix = PREFIX + "/hosted-search/" + main_run
    names = git(repo, "ls-tree", "-r", "--name-only", head, "--", prefix).stdout.decode().splitlines()
    pattern = re.compile(re.escape(prefix) + r"/block-([1-9][0-9]*)-summary\.json\Z")
    blocks = [int(match[1]) for name in names if (match := pattern.fullmatch(name))]
    if not blocks:
        return None
    block = max(blocks)
    base = prefix + "/block-" + str(block)
    paths = {"summary": base + "-summary.json", "audit": base + "-audit.json",
             "snapshot": base + "-snapshot.tar.gz", "sources": prefix + "/source-bindings.json"}
    require(all(path in names for path in paths.values()), "latest committed checkpoint is incomplete")
    blobs = {key: git(repo, "rev-parse", head + ":" + path).stdout.decode().strip()
             for key, path in paths.items()}
    return {"head": head, "run_id": main_run, "block": block, "paths": paths, "blobs": blobs}


def replay_main(repo, selected, work, saved, verifier):
    payloads = {key: git_bytes(repo, selected["head"], path)
                for key, path in selected["paths"].items()}
    old = decode(payloads["audit"])
    summary = decode(payloads["summary"])
    bindings = decode(payloads["sources"])
    require(bindings.get("session_id") == SESSION and bindings.get("search_source_commit") == MAIN_SOURCE,
            "main checkpoint source/session mismatch")
    require(bindings.get("sources") == {name: PINS[name] for name in MAIN_FILES}
            and bindings.get("verifier_sha256") == PINS[MATRIX], "main source pins differ")
    snapshot = extract_snapshot(payloads["snapshot"], work / "independent/exact-sos/main-checkpoint",
                                selected["block"])
    started = time.monotonic()
    report = verifier.verify_snapshot(snapshot)
    for name in ("domain", "binding", "status", "oriented_domain_covered", "cache_records",
                 "split_nodes", "open_frontier", "open_frontier_count", "skipped_snapshot_inputs",
                 "totals", "leaf_details", "snapshot_sha256", "snapshot_files", "source_bindings"):
        require(old.get(name) == report[name], "committed main audit disagrees with exact replay: " + name)
    require(old.get("reviewer_sha256") == PINS[MATRIX], "main audit checker mismatch")
    require(old.get("lean_kernel_verdict") is False and old.get("unoriented_D2_donor_proved") is False
            and old.get("registered_root_proved") is False, "main audit overstates its scope")
    require(type(summary.get("record_count")) is int and summary["record_count"] == report["cache_records"],
            "main record count mismatch")
    require(summary.get("totals") == report["totals"] and
            summary.get("open_frontier") == report["open_frontier_count"], "main summary differs from audit")
    require(summary.get("Lean_acceptance") is False and summary.get("d2_proved") is False,
            "main summary overstates its scope")
    report.update(replayed_at_utc=utc(), replay_elapsed_seconds=time.monotonic() - started,
                  main_checkpoint=selected, archive_sha256=sha(payloads["snapshot"]),
                  archived_audit_sha256=sha(payloads["audit"]), controller_sha256=sha(Path(__file__).read_bytes()))
    write(saved / "main-checkpoint-exact-replay.json", report)
    root = decode((snapshot.parent / "node-00001.json").read_bytes()) if (
        snapshot.parent / "node-00001.json").exists() else None
    available = (RIGHT_PATH in report["open_frontier"] and root is not None
                 and root.get("path") == [] and root.get("split") == ROOT_SPLIT)
    return available, report


def expected_common(work, verifier):
    seed_raw = (work / SEED).read_bytes()
    seed = decode(seed_raw)
    parent = decode((work / PARENT).read_bytes())
    verifier.check_binding(parent, True)
    require(parent.get("path") == [] and parent.get("split") == ROOT_SPLIT,
            "immutable original root does not authenticate the chosen split")
    require(seed.get("domain") == verifier.DOMAIN and seed.get("binding") == verifier.BINDING
            and seed.get("sources") == verifier.SOURCE_HASHES and seed.get("path") == RIGHT_PATH,
            "immutable seed changed domain, source binding, or signed path")
    require(seed.get("synthetic") is True and seed.get("original_cached_record") is False,
            "seed provenance classification changed")
    context = {"domain": verifier.DOMAIN,
               "sources": {str((work / name).resolve()): PINS[name] for name in GENERATOR_FILES},
               "seed_path": RIGHT_PATH, "seed_input_sha256": sha(seed_raw),
               "adaptive_rule": RULE, "split_mode": "dual-capacity", "scope": "conditional_frontier"}
    common = dict(context, binding=sha(canonical(context).encode()), session_id=SESSION,
                  seed_source=str((work / SEED).resolve()), seed_original_binding=verifier.BINDING)
    return common


def validate_common(record, common):
    require(type(record) is dict, "conditional record must be an object")
    for key, value in common.items():
        require(record.get(key) == value, "conditional binding mismatch: " + key)


def audit_conditional_cache(directory, common, verifier):
    seed_path = verifier.signed_path(RIGHT_PATH)
    by_path, ids, inventory, quarantined = {}, set(), [], []
    if directory.exists():
        for path in sorted(directory.iterdir()):
            match = NODE_NAME.fullmatch(path.name)
            require(path.is_file() and not path.is_symlink() and match is not None,
                    "unexpected adaptive cache member")
            raw = path.read_bytes()
            entry = {"name": path.name, "bytes": len(raw), "sha256": sha(raw)}
            try:
                record = decode(raw)
            except (json.JSONDecodeError, UnicodeDecodeError) as error:
                quarantined.append(dict(entry, reason=str(error)))
                continue
            validate_common(record, common)
            actual = verifier.signed_path(record.get("path"))
            require(actual[:len(seed_path)] == seed_path, "conditional record lost exact seed prefix")
            require(verifier.signed_path(record.get("relative_path")) == actual[len(seed_path):],
                    "relative path differs from signed ancestry")
            node = record.get("node")
            require(type(node) is int and node > 0 and node == int(match[2]) and node not in ids,
                    "adaptive node ID/filename mismatch or duplicate")
            require(type(record.get("relative_depth")) is int
                    and record["relative_depth"] == len(actual) - len(seed_path), "relative depth mismatch")
            require(actual not in by_path, "duplicate adaptive signed path")
            require(("tree" in record) != ("split" in record), "closure/split ambiguity")
            require((match[1] == "leaf") == ("tree" in record), "cache constructor filename mismatch")
            allowed = set(common) | {"node", "relative_depth", "path", "relative_path", "bound",
                                     "separation", "moment", "tree", "split"}
            require(set(record) <= allowed, "unexpected conditional record fields")
            if "tree" in record:
                require(type(record["tree"]) is list and len(record["tree"]) == 2
                        and record["tree"][0] == "q", "expected a q cache leaf")
            else:
                verifier.split_row(record["split"])
            ids.add(node)
            by_path[actual] = (path.name, record)
            inventory.append(entry)
    require(not by_path or seed_path in by_path, "conditional cache root is missing")
    visited, leaves, frontier = set(), [], []

    def visit(path):
        item = by_path.get(path)
        if item is None:
            frontier.append(verifier.encoded_path(path))
            return 0
        require(path not in visited, "duplicate adaptive ancestry visit")
        visited.add(path)
        name, record = item
        if "tree" in record:
            before = len(leaves)
            count = verifier.check_tree(record["tree"], verifier.base_rows() + list(path), path, leaves)
            for detail in leaves[before:]:
                detail["record"] = name
            return count
        a, b = verifier.split_row(record["split"])
        return (1 + visit(path + ((a, b),))
                + visit(path + ((tuple(-x for x in a), -b),)))

    splits = visit(seed_path)
    require(visited == set(by_path), "orphan/unreachable adaptive cache record")
    return {"kind": "D2_CONDITIONAL_EXACT_MATRIX_CACHE_REVIEW", "session_id": SESSION,
            "status": "exact_complete_within_seed" if not frontier and not quarantined else "exact_partial_within_seed",
            "scope": "conditional_frontier", "domain": verifier.DOMAIN, "binding": common["binding"],
            "seed_path": RIGHT_PATH, "seed_input_sha256": common["seed_input_sha256"],
            "source_bindings": common["sources"], "controller_sha256": sha(Path(__file__).read_bytes()),
            "matrix_checker_sha256": PINS[MATRIX], "numeric_solver_acceptance_used": False,
            "coverage_complete_within_seed": not frontier and not quarantined,
            "cache_records": len(by_path), "split_nodes": splits,
            "open_frontier": frontier, "open_frontier_count": len(frontier),
            "quarantined_raw_records": quarantined, "inventory": inventory,
            "totals": verifier.totals(leaves), "leaf_details": leaves, **SCOPE_FALSE}


def audit_packet(packet_path, report_path, common, verifier):
    packet = decode(packet_path.read_bytes())
    validate_common(packet, common)
    allowed = set(common) | {"stats", "status", "elapsed", "alpha", "orientation", "tree"}
    require(set(packet) == allowed and packet.get("status") == "exact_conditional_subtree",
            "packet is not the complete declared conditional subtree")
    require(packet.get("alpha") == "2/5" and packet.get("orientation") == [[0, 5]],
            "conditional packet changes alpha/orientation")
    seed_path = verifier.signed_path(RIGHT_PATH)
    leaves = []
    splits = verifier.check_tree(packet["tree"], verifier.base_rows() + list(seed_path), seed_path, leaves)
    result = {"kind": "D2_CONDITIONAL_EXACT_MATRIX_PACKET_REVIEW", "session_id": SESSION,
              "packet_sha256": sha(packet_path.read_bytes()), "scope": "conditional_frontier",
              "domain": verifier.DOMAIN, "binding": common["binding"], "seed_path": RIGHT_PATH,
              "seed_input_sha256": common["seed_input_sha256"], "source_bindings": common["sources"],
              "matrix_checker_sha256": PINS[MATRIX], "controller_sha256": sha(Path(__file__).read_bytes()),
              "coverage_complete_within_seed": True, "split_nodes": splits,
              "totals": verifier.totals(leaves), "leaf_details": leaves, **SCOPE_FALSE}
    write(report_path, result)
    return result


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--repository", required=True, type=Path)
    cli.add_argument("--main-run-id", default="49232761377")
    args = cli.parse_args()
    require(os.environ.get("GITHUB_ACTIONS") == "true"
            and os.environ.get("GITHUB_REPOSITORY") == REPO, "authorized math-work Actions context required")
    require(re.fullmatch(r"[0-9]{1,20}", args.main_run_id) is not None, "main run ID schema")
    run_id = os.environ["GITHUB_RUN_ID"]
    attempt = os.environ.get("GITHUB_RUN_ATTEMPT", "1")
    require(re.fullmatch(r"[0-9]{1,20}", run_id) is not None
            and re.fullmatch(r"[1-9][0-9]{0,5}", attempt) is not None, "hosted run identity schema")
    repo = args.repository.resolve()
    require(Path(git(repo, "rev-parse", "--show-toplevel").stdout.decode().strip()).resolve() == repo,
            "repository argument must be its top level")
    require(git(repo, "diff", "--cached", "--quiet", check=False).returncode == 0,
            "pre-existing staged changes")
    branch = git(repo, "symbolic-ref", "--quiet", "--short", "HEAD", check=False).stdout.decode().strip()
    require(branch in ("", BRANCH), "unexpected local checkout branch")
    if not branch:
        git(repo, "checkout", "-b", BRANCH)
    git(repo, "config", "user.name", "tharunekam")
    git(repo, "config", "user.email", "tharunekam@users.noreply.github.com")
    tag = run_id + "-attempt" + attempt
    saved = repo / PREFIX / "hosted-right-root" / tag
    saved.mkdir(parents=True)
    work = Path(os.environ["RUNNER_TEMP"]).resolve() / ("e12846fb-right-" + tag)
    work.mkdir()
    output_dir = work / "independent/solver-review" / ("right-root-46fb-" + tag)
    decision = {"session_id": SESSION, "run_id": run_id, "run_attempt": attempt,
                "main_run_id": args.main_run_id, "started_at_utc": utc(),
                "scope": "conditional_frontier", "seed_path": RIGHT_PATH,
                "seed_input_sha256": PINS[SEED], "source_commit": SOURCE,
                "controller_sha256": sha(Path(__file__).read_bytes()),
                "publisher_sha256": PUBLISHER_SHA, "launched": False, **SCOPE_FALSE}
    try:
        git(repo, "fetch", "--filter=blob:none", "--depth=1", "--no-tags", "origin", SOURCE)
        for relative, expected in PINS.items():
            data = git_bytes(repo, SOURCE, PREFIX + "/" + relative)
            require(sha(data) == expected, "immutable source hash mismatch: " + relative)
            target = work / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
        mirror = work / "independent/exact-sos/source-snapshot"
        mirror.mkdir()
        for relative in MAIN_FILES:
            (mirror / Path(relative).name).write_bytes((work / relative).read_bytes())
        spec = importlib.util.spec_from_file_location("d2_matrix_exact_review", work / MATRIX)
        verifier = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(verifier)
        verifier.source_snapshots()
        common = expected_common(work, verifier)
        write(saved / "source-bindings.json",
              {"source_commit": SOURCE, "pins": PINS, "conditional_context": common,
               "runtime_paths": {name: str((work / name).resolve()) for name in PINS},
               "controller_sha256": decision["controller_sha256"], **SCOPE_FALSE})
        shutil.copyfile(work / SEED, saved / "seed.json")
        shutil.copyfile(work / PARENT, saved / "authenticated-original-root.json")
        source_entries = [("source-closure/" + name, (work / name).read_bytes()) for name in PINS]
        source_entries += [("source-closure/independent/exact-sos/source-snapshot/" + p.name, p.read_bytes())
                           for p in sorted(mirror.iterdir())]
        source_entries += [("source-closure/harness/hosted_right_root.py", Path(__file__).read_bytes()),
                           ("source-closure/harness/remote_publish.py", (HERE / "remote_publish.py").read_bytes())]
        archive_files(source_entries, saved / "source-closure.tar.gz")
        initial = checkpoint(repo, args.main_run_id)
        if initial is None:
            decision.update(status="skipped_no_committed_main_checkpoint", ended_at_utc=utc())
        else:
            # Numerical dependencies are isolated; search children receive no GitHub API credentials.
            env = os.environ.copy()
            for key in ("GH_TOKEN", "GITHUB_TOKEN", "PYTHONPATH", "E128_D2_RESUME",
                        "E128_D2_SPLIT_MODE", "E128_D2_MAX_DEPTH"):
                env.pop(key, None)
            env.update(PYTHONDONTWRITEBYTECODE="1", PYTHONNOUSERSITE="1",
                       OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1")
            venv = work / "venv"
            run([sys.executable, "-m", "venv", venv], work, env)
            python = venv / "bin/python"
            run([python, "-m", "pip", "install", "numpy==2.1.3", "scipy==1.15.3", "sympy==1.13.3"],
                work, env, 1200)
            smoke = run([python, "-c",
                         "import numpy, scipy, sympy; from scipy.optimize._highspy._core import _Highs; "
                         "_Highs(); print(numpy.__version__, scipy.__version__, sympy.__version__)"], work, env)
            require(smoke.decode().strip() == "2.1.3 1.15.3 1.13.3", "numerical package versions differ")
            versions = run([python, "-m", "pip", "freeze"], work, env).decode()
            write(saved / "numerical-environment.json",
                  {"smoke_stdout": smoke.decode(), "packages": versions, "python": str(python)})
            selected = checkpoint(repo, args.main_run_id)
            require(selected is not None, "main checkpoint disappeared")
            available, replay = replay_main(repo, selected, work, saved, verifier)
            decision["main_checkpoint"] = selected
            if not available:
                decision.update(status="skipped_root_right_not_an_open_authenticated_frontier", ended_at_utc=utc())
            else:
                fresh = checkpoint(repo, args.main_run_id)
                if fresh is None or fresh["block"] != selected["block"] or fresh["blobs"] != selected["blobs"]:
                    decision.update(status="skipped_main_checkpoint_changed_during_replay", ended_at_utc=utc())
                else:
                    decision.update(main_branch_head_before_launch=fresh["head"],
                                    open_in_latest_committed_checkpoint=True,
                                    live_uncommitted_main_cache_inspected=False,
                                    concurrency_scope="Open at the independently replayed committed checkpoint only.")
                    output_dir.mkdir(parents=True)
                    packet = (output_dir / "packet.json").resolve()
                    command = [str(python), str(work / GENERATOR), "--seed-node", str((work / SEED).resolve()),
                               "--mask", "24575", "--heavy", "0,1,2,3,4,5,6,7", "--alpha", "2/5",
                               "--order", "0,5", "--node-limit", "300", "--max-depth", "40",
                               "--split-mode", "dual-capacity", "--output", str(packet)]
                    write(saved / "launch-authorization.json",
                          dict(decision, command=command, node_limit=300, max_relative_depth=40,
                               immutable_parent_sha256=PINS[PARENT],
                               baseline_manifest_sha256=replay["snapshot_sha256"]))
                    clock = time.monotonic()
                    timed_out = False
                    decision.update(command=command)
                    with (saved / "solver.log").open("wb") as log:
                        process = subprocess.Popen(command, cwd=work, env=env, stdout=log,
                                                   stderr=subprocess.STDOUT, start_new_session=True)
                        decision.update(launched=True, process_id=process.pid)
                        try:
                            code = process.wait(timeout=1200)
                        except subprocess.TimeoutExpired:
                            timed_out = True
                            try:
                                os.killpg(process.pid, signal.SIGKILL)
                            except ProcessLookupError:
                                pass
                            code = process.wait()
                    write(saved / "process.json",
                          {"command": command, "returncode": code, "timed_out": timed_out,
                           "elapsed_seconds": time.monotonic() - clock,
                           "numerical_termination_is_not_a_mathematical_verdict": True, **SCOPE_FALSE})
                    cache = packet.parent / (packet.stem + "-nodes")
                    cache_report = audit_conditional_cache(cache, common, verifier)
                    write(saved / "conditional-cache-exact-audit.json", cache_report)
                    accepted = False
                    if packet.exists():
                        # The unchanged wrapper's positional packet becomes an ABSOLUTE
                        # --certificate argument in its original verify_rlt invocation.
                        audit_packet(packet, saved / "conditional-packet-matrix-audit.json", common, verifier)
                        vector_report = output_dir / "conditional-packet-vector-audit.json"
                        vector_command = [str(python), str(work / VECTOR), str(packet.resolve()),
                                          "--report", str(vector_report.resolve())]
                        stdout = run(vector_command, work, env, 1200)
                        receipt = decode(vector_report.read_bytes())
                        require(receipt.get("packet_sha256") == sha(packet.read_bytes())
                                and receipt.get("auditor_sha256") == PINS[VECTOR]
                                and receipt.get("original_verifier_sha256") == PINS["inputs/verify_rlt.py"]
                                and receipt.get("binding") == common["binding"]
                                and receipt.get("domain") == verifier.DOMAIN
                                and receipt.get("seed_path") == RIGHT_PATH
                                and receipt.get("coverage_complete_within_seed") is True
                                and receipt.get("complete_D2_proof") is False
                                and receipt.get("lean_acceptance") is False, "conditional vector receipt mismatch")
                        shutil.copyfile(packet, saved / "exact-conditional-packet.json")
                        shutil.copyfile(vector_report, saved / vector_report.name)
                        write(saved / "conditional-vector-check-command.json",
                              {"command": vector_command, "exit_code": 0, "stdout": stdout.decode(),
                               "seed_sha256": PINS[SEED], "packet_sha256": sha(packet.read_bytes())})
                        accepted = True
                    decision.update(status="conditional_packet_exact_pass" if accepted else "partial_conditional_cache_exact_pass",
                                    complete_conditional_packet_accepted=accepted,
                                    cache_records=cache_report["cache_records"],
                                    checked_leaves=cache_report["totals"]["leaves"],
                                    open_frontier_count=cache_report["open_frontier_count"],
                                    quarantined_records=len(cache_report["quarantined_raw_records"]),
                                    ended_at_utc=utc())
    except Exception as error:
        decision.update(status="failed_without_proof_acceptance", error=str(error), ended_at_utc=utc())
        if output_dir.exists():
            archive_directory(output_dir, saved / "raw-conditional-output.tar.gz")
        write(saved / "decision.json", decision)
        publish(repo, [str(path.relative_to(repo)) for path in saved.iterdir() if path.is_file()],
                "checkpoint: hosted root-right diagnostic")
        raise
    if output_dir.exists():
        archive_directory(output_dir, saved / "raw-conditional-output.tar.gz")
    write(saved / "decision.json", decision)
    publish(repo, [str(path.relative_to(repo)) for path in saved.iterdir() if path.is_file()],
            "checkpoint: hosted root-right conditional cells")
    print("D2_ROOT_RIGHT_RESULT " + canonical(decision), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
