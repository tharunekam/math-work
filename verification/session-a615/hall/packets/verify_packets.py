"""Check a complete negative mask by sized quotation in independent, resumable Lean modules."""
from array import array
import argparse, base64, gzip, hashlib, json, os, shutil, subprocess, sys, time
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
for flag in ("capsule", "hall", "search"):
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
mask = int(os.environ["TARGET_MASK"])
assert mask in (4396,4699)
support = args.hall / str(mask)
helper,namespace,producer = (
    ("Mask4396Encoding","Sized4396","Program") if mask == 4396
    else ("SizedCertificate","Sized","SizedProgram")
)
status = {
    "session_id": "sess-20261210-0059-a615", "status": "IN_PROGRESS", "mask": mask,
    "worker_commit": os.getenv("GITHUB_SHA"), "workflow_run": os.getenv("GITHUB_RUN_ID"),
    "compiler": version, "formal": pinned_programs.FORMAL, "mathlib": pinned_programs.MATHLIB,
    "capsule_sha256": sha(args.capsule), "original_run": 47716471019,
    "verified": [], "scope": "Independent bounded negative subtrees with explicit kernel-checked joins. No external search result is an assumption."
}
def checkpoint():
    save(out / "progress.json", status)
checkpoint()
reused = {}
for directory, modules in [
    (Path("base-oleans"), ["Normal35","PositiveCases","ClassifierSym","MaskSeed",
                              "PackedCert","TailCatalogue","AllProgramCore"]),
]:
    for module in modules:
        row = json.loads((directory / (module + ".json")).read_text())
        expected = capsule["files"][module + ".lean"]["sha256"]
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
solver_source = sources / "rank-search.cpp"
solver = sources / "rank-search"
subprocess.run([sys.executable, str(args.hall / "patch_rank.py"), str(args.search), str(solver_source)], check=True)
subprocess.run(["c++", "-std=c++17", "-O3", str(solver_source), "-o", str(solver)], check=True)
trace = out / "trace"
counts = json.loads(subprocess.check_output([str(solver), str(mask), "0", str(trace), "extras"], text=True,
                                            env=dict(os.environ, E64_RANK="10" if mask == 4699 else "0")))
tokens = array("H")
raw = trace.with_suffix(".tokens")
fixture = json.loads((support / "fixture.json").read_text())
assert sha(raw) == fixture["full_token_sha256"]
tokens.frombytes(raw.read_bytes())
if sys.byteorder != "little":
    tokens.byteswap()
assert counts["complete"] and counts["nodes"] == len(tokens) == fixture["fixture"]["nodes"]
assert counts["models"] == 0 and trace.with_suffix(".models").stat().st_size == 0
assert all(t < 70 or is_split(t) for t in tokens)
status["trace"] = counts
status["trace_sha256"] = sha(raw)
status["solver_source_sha256"] = sha(solver_source)
report({"trace": counts, "sha256": sha(raw)})
spans = [0] * len(tokens)
for i in range(len(tokens) - 1, -1, -1):
    spans[i] = (1 + spans[i+1] + spans[i+1 + spans[i+1]]) if is_split(tokens[i]) else 1
assert spans[0] == len(tokens)
leaf_limit = 1400
bundle_limit = 2500
leaves = []
joins = []
def state_repr(state):
    return ", ".join(hex(pack_rows(rows)) for rows in (*state.a, *state.f))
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
headers = ["", f"namespace Cage70.Checker.{namespace}", "open CageWitness.Examples",
           "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", ""]
tail = ["", f"end Cage70.Checker.{namespace}", ""]
modules = []
def write_source(module, lines):
    path = out / (module + ".lean")
    path.write_text("\n".join(lines))
    modules.append({"module": module, "sha256": sha(path)})
    return module
decoder = support / (helper+".lean")
shutil.copy2(decoder, out / decoder.name)
modules.append({"module": helper, "sha256": sha(decoder)})
results = {}
def tag(i):
    return f"q{mask}n{i}"
for index, rows in enumerate(bundle_rows):
    name = f"SizedM{mask}B{index}"
    lines = [f"import {helper}"] + headers
    for i, state in rows:
        k = tag(i)
        lines += [f"def {k}S : InputState := ⟨{state}⟩",
                  f"def {k}D : Nat := eval% ((encode ({producer}.build allModelAt 96",
                  f"  {k}S.adjP {k}S.adjL {k}S.forbP {k}S.forbL)).2)",
                  f"def {k} : Cert := decode 96 {k}D",
                  f"theorem {k}Ok : checkSeed b c {k} {k}S = true := by decide +kernel",
                  f"#print axioms {k}Ok", ""]
        results[i] = name
    write_source(name, lines + tail)
    modules[-1]["work_nodes"] = sum(spans[i] for i, _ in rows)
    modules[-1]["leaf_count"] = len(rows)
for offset in range(0, len(joins), 96):
    rows = joins[offset:offset+96]
    name = f"SizedM{mask}J{offset // 96}"
    imports = set()
    body = []
    if offset == 0:
        body += [f"theorem q{mask}join {{whole left right : Bool}}",
                 "    (step : whole = (left && right)) (hl : left = true) (hr : right = true) :",
                 "    whole = true := by simpa only [hl, hr, Bool.and_self] using step", ""]
    else:
        imports.add(f"SizedM{mask}J0")
    for i, state, p, l, sym, yes, left, no, right in rows:
        for child in [yes, no]:
            if results[child] != name:
                imports.add(results[child])
        k, y, n = [tag(j) for j in (i,yes,no)]
        ctor = f"Cert.symSplit {p} {l} {sym}" if sym else f"Cert.split {p} {l}"
        body += [f"def {k}S : InputState := ⟨{state}⟩",
                 f"def {k} : Cert := {ctor} {y} {n}",
                 f"theorem {k}Step (yes no : Cert) :",
                 f"    checkSeed b c ({ctor} yes no) {k}S =",
                 f"    (checkSeed b c yes {y}S && checkSeed b c no {n}S) := by rfl",
                 f"theorem {k}Ok : checkSeed b c {k} {k}S = true :=",
                 f"  q{mask}join ({k}Step {y} {n}) {y}Ok {n}Ok", ""]
        results[i] = name
    write_source(name, [f"import {mod}" for mod in sorted(imports)] + headers + body + tail)
    modules[-1]["joins"] = len(rows)
final_name = f"SizedM{mask}Join"
write_source(final_name, [f"import {results[0]}"] + headers + [
    f"theorem mask{mask}_checked :",
    f"    checkFrom b c {tag(0)} (seed {mask} true) (seed {mask} false) = true :=",
    f"  {tag(0)}Ok",
    f"#print axioms mask{mask}_checked",
    "open Erdos64Cage35",
    f"theorem classify{mask} {{R : Lab → Lab → Bool}}",
    f"    (h : ValidInc 35 R) (ht : HasTree 35 R) (hm : tailBlock R = maskBit {mask}) :",
    "    Supports b c R :=",
    f"  classify_mask {mask} h ht hm {tag(0)} mask{mask}_checked",
    f"#print axioms classify{mask}"] + tail)
save(out / "modules.json", modules)
status['standalone_source_bytes'] = sum((out/(row['module']+".lean")).stat().st_size for row in modules)
report({"module_count": len(modules), "leaf_count": len(leaves), "joins": len(joins),
        "standalone_source_bytes": status['standalone_source_bytes']})
started = time.monotonic()
try:
    for row in modules:
        name = row["module"]
        source = out / (name + ".lean")
        assert sha(source) == row["sha256"]
        start = time.monotonic()
        try:
            pinned_programs.compile_module(name, source, out, timeout=150)
        finally:
            if (out / (name+".stdout")).exists():
                report({"file":name+".stdout","content":(out/(name+".stdout")).read_text()})
        row["seconds"] = time.monotonic() - start
        status["verified"].append(row)
        checkpoint()
        report(row)
    status["status"] = "KERNEL_VERIFIED_FULL_MASK"
    status["exit_status"] = 0
    status["final_declaration"] = f"Cage70.Checker.{namespace}.classify{mask}"
    report({"file":final_name+".json","content":(out / (final_name+".json")).read_text()})
except Exception as exc:
    status["status"] = "INCOMPLETE"
    status["detail"] = str(exc)
    raise
finally:
    status["seconds"] = time.monotonic() - started
    checkpoint()
    report({"file":"progress.json","content":(out/"progress.json").read_text()})
