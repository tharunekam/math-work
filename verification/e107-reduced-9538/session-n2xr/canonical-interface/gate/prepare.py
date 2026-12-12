"""Prepare the owned E107 gate from the complete immutable l8f5 baseline."""
from pathlib import Path
import ast, copy, difflib, hashlib, json

P = Path(__file__).resolve().parent
REPO = P.parents[4]
OLD_SESSION = "sess-20261211-2248-l8f5"
SESSION = "sess-20261211-2304-n2xr"
CLAIM = "d5634281e109681bac2c341ca4b1e37b86064e0e"
OLD_GATE = "verification/e107-reduced-9538/session-l8f5/canonical/gate"
GATE = "verification/e107-reduced-9538/session-n2xr/canonical-interface/gate"
WORKFLOW = ".github/workflows/e107-canonical-n2xr.yml"
BASE = "e1153699066dbbc514af8075a7af96bf1d6ac733"

def fp(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def write_json(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n")

original_driver = (P / "baseline/check.py").read_text()
original_workflow = (P / "baseline/workflow.yml").read_text()
original = json.loads((P / "baseline/request.json").read_text())
assert fp(original_driver.encode())["sha256"] == "98ce766925122398e414592fd39d92c810597fd222d3e4a365c6af59f4a98172"
assert fp(original_workflow.encode())["sha256"] == "fb2b3e45998d925cc811df6c05f9511fd144cd9c0674fb5583932004787bffaf"
assert fp((P / "baseline/request.json").read_bytes())["sha256"] == "25080b8ee51a80a0b38f41e06014a0b101fdb6a30c638e840bfe0c8658f68430"
assert original_driver.count(OLD_SESSION) == 1
driver = original_driver.replace(OLD_SESSION, SESSION)
assert driver.replace(SESSION, OLD_SESSION) == original_driver
assert ast.dump(ast.parse(driver.replace(SESSION, OLD_SESSION))) == ast.dump(ast.parse(original_driver))
(P / "check.py").write_text(driver)

request = copy.deepcopy(original)
request["session"] = SESSION
request["claim_commit"] = CLAIM
request["scope"] = ("Exact genuine canonical root interface, meaningful singleton21/rest child "
                    "reduction, and original sample21 trace leaf after the single all_goals "
                    "continuation repair. This verifies the interface chain, not all canonical990 "
                    "leaves or the full problem.")
request["workflow_path"] = WORKFLOW
request["upstream"]["commit"] = BASE
request["upstream"]["tools_tree"] = "83f9c965455be41ed173b8ee5ab2ce9eae341a31"
merger = [r for r in request["upstream"]["trusted_files"] if r["path"] == "tools/merger_loop.sh"]
assert len(merger) == 1 and merger[0]["git_blob"] == "9b70c841b1be29c11337d2a1c85eeed3f2c591a3"
assert merger[0]["bytes"] == 102164
merger[0].update(git_blob="84d00f43a780d8cb7129dd3b7a584b2dc5bd19be", bytes=105345)
names = {"root": "Root.lean", "child": "Child.lean", "leaf": "Leaf.lean"}
expected = {
    "root": (330552, "b3f11c1beb3f2f7b0fd15175474352308709280d3eb08fa1e9f16cbda751ec4b", "66aa13f11663587681fd3c25617f647523512aea"),
    "child": (98762, "09271e20a35a25b673f43b5654db0f264a9dc360d642fdc267ef21eea5c2a143", "2bfbe76496c645ad6b5f33191d0770516944891b"),
    "leaf": (2862, "4cdca27ecef91eb0f668ad27cd520078255b5d0772e4acec1fe81abd2c5d2111", "076297824632374a679ecee50391e5d28d252c3c"),
}
source_maps = []
for old, row in zip(original["stages"], request["stages"]):
    dest = "lemmas/E107CanonicalN2xr/" + names[row["id"]]
    raw = (REPO / dest).read_bytes()
    ident = fp(raw)
    assert (ident["bytes"], ident["sha256"], ident["git_blob"]) == expected[row["id"]]
    if row["id"] == "root":
        new = b"(simp_all [Row.lits, Satisfied, Atom.value]; all_goals grind)"
        before = b"(simp_all [Row.lits, Satisfied, Atom.value]; grind)"
        assert raw.count(new) == 1
        inverse = raw.replace(new, before, 1)
        assert fp(inverse) == {k: old[k] for k in ("bytes", "sha256", "git_blob")}
    else:
        assert ident == {k: old[k] for k in ("bytes", "sha256", "git_blob")}
    source_maps.append((old["source_path"], dest))
    row.update(ident, source_path=dest)
    assert {k:v for k,v in row.items() if k not in ("source_path","bytes","sha256","git_blob")} == {
        k:v for k,v in old.items() if k not in ("source_path","bytes","sha256","git_blob")}

for key in ("schema", "enabled", "runtime", "canonical", "audit", "execution"):
    assert request[key] == original[key], key
for row in original["canonical"]:
    assert fp((P / "fresh-canonical" / row["path"]).read_bytes()) == {
        k:row[k] for k in ("bytes","sha256","git_blob")}
request["provenance"]["repair_session"] = SESSION
request["provenance"]["repair_claim_commit"] = CLAIM
request["provenance"]["repair_original_worker"] = "c5ebfd9ef12852631f1f28a64358ab20240c2762"
request["provenance"]["repair"] = "Only all_goals plus its following space is inserted at original root line2817; all other three-source bytes and original credits remain unchanged."
write_json(P / "request.json", request)

mapping = source_maps + [
    ("/lemmas/E107CanonicalL8f5/candidate/", "/lemmas/E107CanonicalN2xr/"),
    (OLD_GATE, GATE),
    ("e107-canonical-l8f5", "e107-canonical-n2xr"),
    ("real child l8f5", "real child n2xr"),
    (original["upstream"]["commit"], BASE),
]
workflow = original_workflow
for old, new in mapping:
    assert old in workflow, old
    workflow = workflow.replace(old, new)
reverse = workflow
for old, new in reversed(mapping):
    reverse = reverse.replace(new, old)
assert reverse == original_workflow
(P / "e107-canonical-n2xr.yml").write_text(workflow)

def delta(a, b, path=""):
    if isinstance(a, dict) and isinstance(b, dict):
        result = []
        for key in sorted(set(a) | set(b)):
            here = path + "/" + key
            result += delta(a.get(key), b.get(key), here)
        return result
    if isinstance(a, list) and isinstance(b, list) and len(a) == len(b):
        return sum((delta(x, y, path + "/" + str(i)) for i,(x,y) in enumerate(zip(a,b))), [])
    return [] if a == b else [{"path":path,"before":a,"after":b}]

for name, old, new in [("driver", original_driver, driver), ("workflow", original_workflow, workflow)]:
    (P / (name + "-adaptation.patch")).write_text("".join(difflib.unified_diff(
        old.splitlines(keepends=True), new.splitlines(keepends=True),
        fromfile="baseline/" + name, tofile="owned/" + name)))
report = {
    "session_id": SESSION, "status": "PREPARED_NOT_LAUNCHED",
    "original_worker": "c5ebfd9ef12852631f1f28a64358ab20240c2762",
    "claim_commit": CLAIM, "canonical_base": BASE,
    "driver_identical_except_one_session_literal": True,
    "driver_ast_identical_after_session_reversal": True,
    "workflow_reverses_byte_exactly_after_documented_mapping": True,
    "workflow_mapping": [{"old":a,"new":b} for a,b in mapping],
    "protected_request_fields_unchanged": ["schema","enabled","runtime","canonical","audit","execution"],
    "request_changes": delta(original, request),
    "stages": [r["id"] for r in request["stages"]],
    "strict_native_modules": 4, "public_axiom_reports": 7, "exact_type_examples": 3,
    "source_inverse_and_all_six_fresh_canonical_byte_checks": True,
    "stock_sequence_accepted": False, "strict_native_sequence_accepted": False,
    "all_990_canonical_leaves_proved": False, "root_problem_proved": False,
    "files": {name:fp((P/name).read_bytes()) for name in
              ("check.py","request.json","e107-canonical-n2xr.yml")},
    "limits": ["No Lean command was run by this preparer.",
               "The genuine unchanged stock root-child-leaf and strict native compiler/kernel gates remain required.",
               "leanchecker is a separate replay entry point of the same Lean kernel, not an independent implementation."],
}
write_json(P / "preparation-review.json", report)
print(json.dumps({"status":report["status"],"files":report["files"],
                  "request_changed_leaf_fields":len(report["request_changes"])}))
