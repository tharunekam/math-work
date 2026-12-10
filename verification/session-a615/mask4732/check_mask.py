"""Check a complete pruned mask in independent, resumable Lean modules."""
from array import array
import argparse, base64, gzip, hashlib, json, os, shutil, subprocess, sys, time
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
for flag in ("capsule", "hall", "search", "lemmas"):
    parser.add_argument("--" + flag, type=Path, required=True)
args = parser.parse_args()
for flag in vars(args):
    setattr(args, flag, getattr(args, flag).resolve())
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def save(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n")
def report(data):
    print(json.dumps(data), flush=True)

assert sha(args.capsule) == "841c82930c10503ba1382dc451166365e4c3ea46f23e045b257bec6902ea9136"
capsule = json.loads(args.capsule.read_text())
sources = Path("mask-inputs").resolve()
sources.mkdir(exist_ok=True)
for name, entry in capsule["files"].items():
    assert Path(name).name == name
    data = gzip.decompress(base64.b64decode(entry["gzip_base64"], validate=True))
    assert hashlib.sha256(data).hexdigest() == entry["sha256"]
    (sources / name).write_bytes(data)
sys.path[:0] = [str(sources), str(args.hall)]
import pinned_programs
from dead_transcript import State, trees
from program_shards import advance
from pack_hall import pack_rows, is_split, is_negative_leaf

version = pinned_programs.verify_environment()
out = Path("results").resolve()
out.mkdir(exist_ok=True)
mask = 4732
status = {
    "session_id": "sess-20261210-0059-a615", "status": "IN_PROGRESS", "mask": mask,
    "worker_commit": os.getenv("GITHUB_SHA"), "workflow_run": os.getenv("GITHUB_RUN_ID"),
    "compiler": version, "formal": pinned_programs.FORMAL, "mathlib": pinned_programs.MATHLIB,
    "capsule_sha256": sha(args.capsule), "hall_run": 48452573768, "original_run": 47716471019,
    "verified": [], "scope": "One complete negative Hall certificate mask under the standard semantic checker."
}
def checkpoint():
    save(out / "progress.json", status)
checkpoint()
reused = {}
for directory, modules in [
    (Path("base-oleans"), ["Normal35", "PositiveCases", "ClassifierSym", "MaskSeed", "PackedCert"]),
    (Path("hall-oleans"), ["ClassifierHallGeometry", "ClassifierHall", "ClassifierCertificateBridge"]),
]:
    for module in modules:
        row = json.loads((directory / (module + ".json")).read_text())
        expected = (capsule["files"][module + ".lean"]["sha256"] if directory.name == "base-oleans"
                    else sha(args.lemmas / (module + ".lean")))
        assert row["status"] == "VERIFIED" and row["source_sha256"] == expected
        assert row["formal"] == pinned_programs.FORMAL and row["mathlib"] == pinned_programs.MATHLIB
        assert row["lean"].startswith("Lean (version 4.33.1,")
        assert sha(directory / (module + ".stdout")) == row["stdout_sha256"]
        assert all(set(ax) <= pinned_programs.SAFE for ax in row["axioms"].values())
        assert module + ".olean" in row["objects"]
        for name, digest in row["objects"].items():
            assert Path(name).name == name and sha(directory / name) == digest
            shutil.copy2(directory / name, name)
        reused[module] = row
save(out / "reused.json", reused)
solver_source = sources / "hall-search.cpp"
solver = sources / "hall-search"
subprocess.run([sys.executable, str(args.hall / "patch_search.py"), str(args.search), str(solver_source)], check=True)
subprocess.run(["c++", "-std=c++17", "-O3", str(solver_source), "-o", str(solver)], check=True)
trace = out / "trace"
counts = json.loads(subprocess.check_output([str(solver), str(mask), "0", str(trace), "extras", "hall"], text=True))
tokens = array("H")
raw = trace.with_suffix(".tokens")
assert sha(raw) == "d3ab86e302cd82d20e1542b9ae0f56891c8358bec2bcfdf1abaeecea843efd8f"
tokens.frombytes(raw.read_bytes())
if sys.byteorder != "little":
    tokens.byteswap()
assert counts["complete"] and counts["nodes"] == len(tokens) == 10581
assert counts["models"] == 0 and trace.with_suffix(".models").stat().st_size == 0
assert all(is_split(t) or is_negative_leaf(t) for t in tokens)
assert all((t - 30000) % 64 != 0 for t in tokens if 30000 <= t < 34480)
status["trace"] = counts
status["trace_sha256"] = sha(raw)
status["solver_source_sha256"] = sha(solver_source)
status["radius"] = sum(28500 <= t < 28570 for t in tokens)
status["hall"] = sum(30000 <= t < 34480 for t in tokens)
report({"trace": counts, "radius": status["radius"], "hall": status["hall"]})
spans = [0] * len(tokens)
for i in range(len(tokens) - 1, -1, -1):
    spans[i] = (1 + spans[i+1] + spans[i+1 + spans[i+1]]) if is_split(tokens[i]) else 1
assert spans[0] == len(tokens)
leaf_limit = 63
bundle_limit = 384
leaves = []
joins = []
def state_repr(state):
    return " ".join(hex(pack_rows(rows)) for rows in (*state.a, *state.f))
def walk(index, state):
    if spans[index] <= leaf_limit:
        leaves.append((index, state_repr(state)))
        return
    token = tokens[index]
    assert is_split(token)
    code, line = divmod(token - 70, 35)
    sym, point = divmod(code, 35)
    left, right = advance(state, point, line, sym)
    yes = index + 1
    no = yes + spans[yes]
    walk(yes, left)
    walk(no, right)
    joins.append((index, state_repr(state), point, line, sym, yes, state_repr(left), no, state_repr(right)))
walk(0, State.of(trees(sources / "ClassifierSym.lean"), mask))
assert len(leaves) == len(joins) + 1
assert sum(spans[i] for i, _ in leaves) + len(joins) == len(tokens)
status["leaf_limit"] = leaf_limit
status["leaf_count"] = len(leaves)
status["join_count"] = len(joins)
status["bundle_limit"] = bundle_limit
bundle_rows = []
pending = []
cost = 0
for i, state in leaves:
    if pending and cost + spans[i] > bundle_limit:
        bundle_rows.append(pending)
        pending = []
        cost = 0
    pending.append((i, state))
    cost += spans[i]
if pending:
    bundle_rows.append(pending)
status["bundle_count"] = len(bundle_rows)
checkpoint()
headers = ["", "namespace Cage70.Checker", "open CageWitness.Examples",
           "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", ""]
tail = ["", "end Cage70.Checker", ""]
modules = []
def write_source(module, lines):
    path = out / (module + ".lean")
    path.write_text("\n".join(lines))
    modules.append({"module": module, "sha256": sha(path)})
    return module
decoder = args.hall / "ClassifierHallPacked.lean"
shutil.copy2(decoder, out / decoder.name)
modules.append({"module": decoder.stem, "sha256": sha(decoder)})
results = {}
for index, rows in enumerate(bundle_rows):
    name = f"HallM4732B{index}"
    lines = ["import ClassifierHallPacked", "import PackedCert"] + headers
    for i, state in rows:
        tag = f"hall4732n{i}"
        packed = hex(sum(token << (16 * j) for j, token in enumerate(tokens[i:i+spans[i]])))
        lines += [f"def {tag} : HallCert := (decodeHallCert (fun _ => defaultWitness) noHallRef 64 {packed}).1",
                  f"theorem {tag}Ok : checkHall b c {tag} {state} = true := by decide +kernel",
                  f"#print axioms {tag}Ok", ""]
        results[i] = name
    write_source(name, lines + tail)
    modules[-1]["work_nodes"] = sum(spans[i] for i, _ in rows)
    modules[-1]["leaf_count"] = len(rows)
for offset in range(0, len(joins), 96):
    rows = joins[offset:offset+96]
    name = "HallM4732J" + str(offset // 96)
    imports = set()
    body = []
    if offset == 0:
        body += ["theorem hall4732join {whole left right : Bool}",
                 "    (step : whole = (left && right)) (hl : left = true) (hr : right = true) :",
                 "    whole = true := by simpa only [hl, hr, Bool.and_self] using step", ""]
    else:
        imports.add("HallM4732J0")
    for i, state, p, l, sym, yes, left, no, right in rows:
        for child in [yes, no]:
            if results[child] != name:
                imports.add(results[child])
        tag, ytag, ntag = [f"hall4732n{j}" for j in (i, yes, no)]
        ctor = f"HallCert.symSplit {p} {l} {sym}" if sym else f"HallCert.split {p} {l}"
        body += [f"def {tag} : HallCert := {ctor} {ytag} {ntag}",
                 f"theorem {tag}Step (yes no : HallCert) :",
                 f"    checkHall b c ({ctor} yes no) {state} =",
                 f"    (checkHall b c yes {left} && checkHall b c no {right}) := by rfl",
                 f"theorem {tag}Ok : checkHall b c {tag} {state} = true :=",
                 f"  hall4732join ({tag}Step {ytag} {ntag}) {ytag}Ok {ntag}Ok", ""]
        results[i] = name
    write_source(name, [f"import {mod}" for mod in sorted(imports)] + headers + body + tail)
    modules[-1]["joins"] = len(rows)
write_source("HallM4732Join", [f"import {results[0]}", "import ClassifierCertificateBridge"] + headers + [
    "theorem verifiedHall4732 :",
    "    checkFromHall b c hall4732n0 (seed 4732 true) (seed 4732 false) = true :=",
    "  hall4732n0Ok",
    "#print axioms verifiedHall4732",
    "theorem existsHall4732 :",
    "    ∃ cert : HallCert, checkFromHall b c cert (seed 4732 true) (seed 4732 false) = true :=",
    "  ⟨hall4732n0, verifiedHall4732⟩",
    "#print axioms existsHall4732",
    "open Erdos64Cage35",
    "theorem classify4732 {R : Lab → Lab → Bool}",
    "    (h : ValidInc 35 R) (ht : HasTree 35 R) (hm : tailBlock R = maskBit 4732) :",
    "    Supports b c R :=",
    "  classify_mask_hall 4732 h ht hm hall4732n0 verifiedHall4732",
    "#print axioms classify4732"] + tail)
save(out / "modules.json", modules)
report({"module_count": len(modules), "leaf_count": len(leaves), "joins": len(joins)})
started = time.monotonic()
try:
    for row in modules:
        name = row["module"]
        source = out / (name + ".lean")
        assert sha(source) == row["sha256"]
        start = time.monotonic()
        pinned_programs.compile_module(name, source, out, timeout=2400)
        row["seconds"] = time.monotonic() - start
        status["verified"].append(row)
        checkpoint()
        report(row)
    status["status"] = "KERNEL_VERIFIED_FULL_HALL_MASK"
    status["final_declaration"] = "Cage70.Checker.verifiedHall4732"
    report({"final_receipt": json.loads((out / "HallM4732Join.json").read_text()),
            "stdout": (out / "HallM4732Join.stdout").read_text()})
except Exception as exc:
    status["status"] = "INCOMPLETE"
    status["detail"] = str(exc)
    raise
finally:
    status["seconds"] = time.monotonic() - started
    checkpoint()
