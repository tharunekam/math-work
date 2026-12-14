#!/usr/bin/env python3
"""Derive the exact twelve-module finite gate from the accepted predecessor."""
import ast
import copy
import hashlib
import importlib.util
import json
from pathlib import Path

ROOT = Path("/workspace/scratch/448e01ac7b0a")
HERE = ROOT / "e1191-026b/fixed-width"
OLD = ROOT / "e1191-026b/verifier/packet"
OUT = HERE / "packet"
OUT.mkdir(exist_ok=True)
PREFIX = "verification/erdos1191/session-026b/fixed-width-lower-mass"
WORKFLOW = ".github/workflows/e1191-fixed-width-026b.yml"
CLAIM = "521460f935db30a6334e84364af75f96de42f757"
SESSION = "sess-20261214-0607-026b"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n")


old_text = (OLD / "check.py").read_text()
old_ast = ast.parse(old_text)
functions = {
    n.name: ast.get_source_segment(old_text, n)
    for n in old_ast.body if isinstance(n, ast.FunctionDef)
}
constants = {}
for node in old_ast.body:
    if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
        try:
            constants[node.targets[0].id] = ast.literal_eval(node.value)
        except (ValueError, TypeError):
            pass
old_manifest = json.loads((OLD / "source-bindings.json").read_text())
accepted = json.loads((OLD / "accepted-source-bindings.json").read_text())
provenance = json.loads((OLD / "dependency-provenance.json").read_text())
assert len(provenance["sources"]) == 10
assert accepted["sources"][:10] == provenance["sources"]
assert sha((OLD / "accepted-source-bindings.json").read_bytes()) == "522cf2af4848a40a2eb083050c28c7cf4ce8a3da1e95f200dd758634738506c4"

inventory_file = OUT / "source_inventory.py"
inventory_file.write_bytes((OLD / "source_inventory.py").read_bytes())
spec = importlib.util.spec_from_file_location("fixed_width_inventory", inventory_file)
inventory_module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(inventory_module)
inventory = inventory_module.inventory

new_sources = [
    (
        "lemmas.E1191Session026b.FixedWidthLowerMass",
        "lemmas/E1191Session026b/FixedWidthLowerMass.lean",
        HERE / "source/FixedWidthLowerMass.lean",
        "new_component",
        [
            "E1191Session026b.FixedWidthLowerMass.low_annular_proxy_mass_from_upper_mean",
            "E1191Session026b.FixedWidthLowerMass.low_annular_proxy_mass_fixed_width",
        ],
    ),
    (
        "ExpectedTypesFixedWidth026b",
        PREFIX + "/ExpectedTypesFixedWidth026b.lean",
        HERE / "review/ExpectedTypesFixedWidth026b.lean",
        "independent_contracts",
        [
            "ExpectedTypesFixedWidth026b.low_annular_proxy_mass_from_upper_mean_exact",
            "ExpectedTypesFixedWidth026b.low_annular_proxy_mass_fixed_width_exact",
        ],
    ),
]
sources = copy.deepcopy(provenance["sources"])
new_names, new_imports, new_paths = {}, {}, {}
for module, repository_path, local_path, origin, names in new_sources:
    data = local_path.read_bytes()
    inv = inventory(data.decode())
    assert [d["name"] for d in inv["public_declarations"]] == names
    assert inv["original_prints"] == []
    new_names[module] = names
    new_imports[module] = inv["imports"]
    new_paths[module] = repository_path
    sources.append({
        "module": module,
        "candidate_path": repository_path,
        "stage_path": module.replace(".", "/") + ".lean",
        "candidate_bytes": len(data),
        "candidate_sha256": sha(data),
        "candidate_git_blob": blob(data),
        "origin": origin,
        "internal_imports": [
            s.split()[-1] for s in inv["imports"]
            if s.split()[-1].split(".")[0] not in {"Mathlib", "Init", "Std", "Lean", "Lake"}
        ],
        "native_module_companions_expected": data.startswith(b"module\n"),
        "inventory": inv,
    })
modules = [row["module"] for row in sources]
audit_names = {
    row["module"]: [d["name"] for d in row["inventory"]["public_declarations"]]
    for row in sources
}
seen = set()
for row in sources:
    assert set(row["internal_imports"]) <= seen
    seen.add(row["module"])
counts = {
    "expected_dependency_modules": 10,
    "expected_target_modules": 12,
    "expected_generated_public_reports": sum(map(len, audit_names.values())),
    "expected_original_compile_reports": sum(len(r["inventory"]["original_prints"]) for r in sources),
    "expected_setup_and_proof_command_count": 4 + 3 * len(sources),
    "expected_independent_expanded_contracts": 2,
    "expected_native_object_and_companion_count": sum(
        3 if r["native_module_companions_expected"] else 1 for r in sources
    ),
}
reference = copy.deepcopy(old_manifest["accepted_baseline"])
reference["scope"] = "accepted original 15-module late-forward gate; this gate reuses exactly its first ten source rows"
reference["source_transformation"] = "no change to the ten original dependency bytes; append the new finite helper and independent literal contracts"
scope = "finite fixed-width low-annular lower-mass theorem and its literal fixed-width specialization only"

header = '''#!/usr/bin/env python3
"""Strict twelve-module finite fixed-width gate, derived from accepted 026b code."""
import hashlib
import importlib.util
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

sys.dont_write_bytecode = True
ROOT = Path.cwd()
HARNESS, BASELINE, FORMAL, STAGE, RESULT = [ROOT / p for p in
    ["harness", "baseline", "formal", "stage", "result"]]
'''
definitions = {
    "WORKFLOW": WORKFLOW,
    "BASE": constants["BASE"],
    "CLAIM": CLAIM,
    "FC": constants["FC"],
    "MATHLIB": constants["MATHLIB"],
    "LEAN": constants["LEAN"],
    "GENERATED_SHA": constants["GENERATED_SHA"],
    "MODULES": modules,
    "NEW_NAMES": new_names,
    "NEW_IMPORTS": new_imports,
    "NEW_PATHS": new_paths,
    "EXPECTED_COUNTS": counts,
    "ACCEPTED_BASELINE": reference,
    "SCOPE": scope,
    "ALLOWED": constants["ALLOWED"],
    "EXECUTABLE_SHA256": constants["EXECUTABLE_SHA256"],
    "PACKAGE_REVISIONS": old_manifest["package_revisions"],
    "LEAN_ARCHIVE_SHA256": constants["LEAN_ARCHIVE_SHA256"],
    "LEAN_ARCHIVE_BYTES": constants["LEAN_ARCHIVE_BYTES"],
    "FC_MANIFEST_SHA256": constants["FC_MANIFEST_SHA256"],
}
header += "REL = Path(" + repr(PREFIX) + ")\n"
header += "\n".join(k + " = " + repr(v) for k, v in definitions.items()) + "\n"
header += '''
_spec = importlib.util.spec_from_file_location("fixed_width_inventory", Path(__file__).with_name("source_inventory.py"))
_inventory_module = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_inventory_module)
inventory = _inventory_module.inventory
'''

source_function = '''
def source():
    RESULT.mkdir(exist_ok=True)
    need(not STAGE.exists() or not any(STAGE.iterdir()), "source staging must be empty")
    STAGE.mkdir(exist_ok=True)
    need(git(BASELINE, "rev-parse", "HEAD") == BASE, "actual original baseline commit")
    harness_commit = git(HARNESS, "rev-parse", "HEAD")
    need(os.environ.get("GITHUB_SHA") == harness_commit, "actual workflow source commit")
    manifest = json.loads((HARNESS / REL / "source-bindings.json").read_text())
    provenance = json.loads((HARNESS / REL / "dependency-provenance.json").read_text())
    need(manifest["new_claim_commit"] == CLAIM, "exact ownership claim")
    need(manifest["baseline_commit"] == provenance["baseline_commit"] == BASE, "manifest baseline")
    need(sha(HARNESS / REL / "dependency-provenance.json") == manifest["dependency_provenance_sha256"],
         "original dependency provenance hash")
    need(sha(HARNESS / REL / "source_inventory.py") == manifest["source_inventory_sha256"], "inventory source hash")
    need(sha(HARNESS / REL / "check.py") == manifest["driver_sha256"], "actual driver hash")
    need(sha(HARNESS / WORKFLOW) == sha(HARNESS / REL / "prepared-workflow.yml") == manifest["workflow_sha256"],
         "actual source-bound workflow hash")
    need(manifest["registered_H2_proved"] is False and manifest["root_proved"] is False and manifest["stock_verdict"] is None,
         "finite research scope boundary")
    need([row["module"] for row in manifest["sources"]] == MODULES, "module order")
    need([row["module"] for row in provenance["sources"]] == MODULES[:10], "original dependency order")
    accepted_path = HARNESS / REL / "accepted-source-bindings.json"
    need(sha(accepted_path) == ACCEPTED_BASELINE["manifest_sha256"], "accepted reference manifest hash")
    accepted = json.loads(accepted_path.read_text())
    need(manifest["accepted_baseline"] == ACCEPTED_BASELINE, "accepted run and source binding")
    need(manifest["sources"][:10] == accepted["sources"][:10] == provenance["sources"],
         "all ten original accepted source bindings unchanged")
    need({name: manifest["audit_names"][name] for name in MODULES[:10]} ==
         {name: accepted["audit_names"][name] for name in MODULES[:10]},
         "all ten original accepted public audit inventories unchanged")
    need(accepted["expected_target_modules"] == 15 and
         accepted["expected_generated_public_reports"] == 112 and
         accepted["expected_original_compile_reports"] == 18 and
         accepted["expected_setup_and_proof_command_count"] == 49,
         "historical accepted reference dimensions unchanged")
    need(manifest["package_revisions"] == PACKAGE_REVISIONS and manifest["executable_sha256"] == EXECUTABLE_SHA256,
         "runtime pin inventory")
    need(manifest["formal_conjectures_commit"] == FC and manifest["mathlib_commit"] == MATHLIB and
         manifest["lean_commit"] == LEAN and manifest["lean_archive_sha256"] == LEAN_ARCHIVE_SHA256 and
         manifest["lean_archive_bytes"] == LEAN_ARCHIVE_BYTES and manifest["formal_manifest_sha256"] == FC_MANIFEST_SHA256,
         "toolchain pins")
    generated = extraction(provenance["extraction_inputs"])
    frozen = {row["module"]: row for row in provenance["sources"]}
    copies, names_by_module = [], {}
    for row in manifest["sources"]:
        name = row["module"]
        rel = module_path(name)
        need(row["stage_path"] == str(rel), "module path: " + name)
        candidate = HARNESS / row["candidate_path"]
        need(candidate.stat().st_size == row["candidate_bytes"] and sha(candidate) == row["candidate_sha256"],
             "candidate bytes: " + name)
        if name in frozen:
            need(row == frozen[name], "unchanged original dependency binding: " + name)
            if name == "W96WeightInput":
                need(row["origin"] == "deterministic_original_extraction" and candidate.read_bytes() == generated.read_bytes(),
                     "original W96 regeneration")
            else:
                need(row["origin"] == "immutable_dependency", "original source origin")
            immutable(row)
        else:
            need(name in NEW_NAMES and row["candidate_path"] == NEW_PATHS[name], "exact owned source path")
            need(row["origin"] == ("independent_contracts" if name == "ExpectedTypesFixedWidth026b" else "new_component"),
                 "owned source origin: " + name)
        actual = inventory(candidate.read_text())
        need(actual == row["inventory"], "complete source inventory: " + name)
        internal = [line.split()[-1] for line in actual["imports"]
                    if line.split()[-1].split(".")[0] not in {"Mathlib", "Init", "Std", "Lean", "Lake"}]
        need(row["internal_imports"] == internal and set(internal) <= set(names_by_module),
             "complete topological import closure: " + name)
        need(row["native_module_companions_expected"] == candidate.read_bytes().startswith(b"module\\n"),
             "module-object format binding")
        names = [declaration["name"] for declaration in actual["public_declarations"]]
        if name in NEW_NAMES:
            need(names == NEW_NAMES[name], "new exact public names: " + name)
            need(actual["imports"] == NEW_IMPORTS[name] and actual["original_prints"] == [],
                 "new exact source commands: " + name)
            need(git(HARNESS, "rev-parse", "HEAD:" + row["candidate_path"]) == row["candidate_git_blob"],
                 "new source Git binding: " + name)
        names_by_module[name] = names
        copy(candidate, STAGE / rel)
        copy(candidate, RESULT / "sources" / rel)
        audit_name = "Audit_" + name.replace(".", "_")
        audit = "import " + name + "\\n\\n" + "\\n".join("#print axioms " + n for n in names) + "\\n"
        (STAGE / (audit_name + ".lean")).write_text(audit)
        copy(STAGE / (audit_name + ".lean"), RESULT / "audits" / (audit_name + ".lean"))
        copies.append({**row, "public_names": names, "original_prints": actual["original_prints"],
                       "audit_name": audit_name, "audit_source_sha256": sha(STAGE / (audit_name + ".lean")),
                       "baseline_signature_comparison": "identical immutable bytes" if name in frozen else None})
    need(names_by_module == manifest["audit_names"], "complete named audit inventory")
    need(all(manifest[key] == value for key, value in EXPECTED_COUNTS.items()), "exact gate dimensions")
    need(len(copies) == EXPECTED_COUNTS["expected_target_modules"], "all original and new modules")
    need(sum(map(len, names_by_module.values())) == EXPECTED_COUNTS["expected_generated_public_reports"],
         "all generated named axiom reports")
    need(sum(len(row["original_prints"]) for row in copies) == EXPECTED_COUNTS["expected_original_compile_reports"],
         "all original source axiom reports")
    need(len(names_by_module["ExpectedTypesFixedWidth026b"]) ==
         EXPECTED_COUNTS["expected_independent_expanded_contracts"], "both independent literal contracts")
    need(sum(3 if row["native_module_companions_expected"] else 1 for row in copies) ==
         EXPECTED_COUNTS["expected_native_object_and_companion_count"], "all required native object modes")
    for name in ["source-bindings.json", "accepted-source-bindings.json", "dependency-provenance.json",
                 "source_inventory.py", "check.py", "prepared-workflow.yml"]:
        copy(HARNESS / REL / name, RESULT / name)
    write("source-authentication.json", {
        "session_id": "sess-20261214-0607-026b", "harness_commit": harness_commit,
        "baseline_commit": BASE, "ownership_claim_commit": CLAIM,
        "accepted_baseline": ACCEPTED_BASELINE, "sources": copies,
        "driver_sha256": sha(HARNESS / REL / "check.py"),
        "manifest_sha256": sha(HARNESS / REL / "source-bindings.json"), "audit_names": names_by_module,
        "inventory_sha256": sha(HARNESS / REL / "source_inventory.py"),
        "workflow_sha256": sha(HARNESS / WORKFLOW),
        "canonical_snapshot": manifest["canonical_snapshot"], "scope": SCOPE,
        "registered_H2_proved": False, "root_proved": False, "stock_verdict": None})
'''
unchanged = [
    "need", "sha", "write", "git", "executable_pins", "command", "diagnostics",
    "copy", "module_path", "immutable", "extraction", "axiom_reports", "artifact_manifest",
]
setup = functions["setup"].replace("e1191-late-annular-026b-runtime", "e1191-fixed-width-026b-runtime")
check = functions["check"].replace(
    "each of 31 actual target modules; not a replay of the full Mathlib import closure",
    "each of 12 actual target modules; not a replay of the full Mathlib import closure",
)
main = old_text[old_text.index('if __name__ == "__main__":'):]
driver = header + "\n\n" + "\n\n".join(functions[n] for n in unchanged) + "\n\n" + source_function + "\n\n" + setup + "\n\n" + check + "\n\n" + main
ast.parse(driver)
(OUT / "check.py").write_text(driver)
(OUT / "accepted-source-bindings.json").write_bytes((OLD / "accepted-source-bindings.json").read_bytes())
(OUT / "dependency-provenance.json").write_bytes((OLD / "dependency-provenance.json").read_bytes())
(OUT / "ExpectedTypesFixedWidth026b.lean").write_bytes((HERE / "review/ExpectedTypesFixedWidth026b.lean").read_bytes())

def expr(value):
    return chr(36) + "{{ " + value + " }}"

harness_paths = sorted(
    {"/" + WORKFLOW, "/" + PREFIX + "/"} |
    {"/" + row["candidate_path"] for row in sources} |
    {"/" + row["candidate_path"] for row in provenance["extraction_inputs"]}
)
baseline_paths = sorted(
    {"/" + row["original_path"] for row in provenance["sources"]} |
    {"/" + row["original_path"] for row in provenance["extraction_inputs"]}
)
workflow = f"""name: Verify Erdos1191 fixed-width lower mass 026b
on:
  push:
    branches: [swarm/problem-Erdos1191.erdos_1191.parts.i]
    paths: ['{WORKFLOW}']
permissions:
  contents: read
concurrency:
  group: e1191-fixed-width-026b
  cancel-in-progress: false
jobs:
  fixed-width:
    if: github.repository == 'tharunekam/math-work'
    runs-on: ubuntu-24.04
    timeout-minutes: 120
    steps:
      - name: Read exact candidate and frozen source bindings
        uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262
        with:
          ref: {expr("github.sha")}
          path: harness
          persist-credentials: false
          sparse-checkout-cone-mode: false
          sparse-checkout: |
""" + "".join("            " + p + "\n" for p in harness_paths) + f"""      - name: Read original W96 extraction and immutable dependencies
        uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262
        with:
          ref: {constants["BASE"]}
          path: baseline
          persist-credentials: false
          sparse-checkout-cone-mode: false
          sparse-checkout: |
""" + "".join("            " + p + "\n" for p in baseline_paths) + f"""      - name: Authenticate twelve sources and regenerate original W96 input
        run: python3 -I -u harness/{PREFIX}/check.py source
      - name: Read pinned Formal Conjectures environment
        uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262
        with:
          repository: google-deepmind/formal-conjectures
          ref: {constants["FC"]}
          path: formal
          persist-credentials: false
      - name: Authenticate exact Lean executables and pinned package cache
        run: python3 -I -u harness/{PREFIX}/check.py setup
      - name: Strict compile named axiom audits and separate native replay
        run: python3 -I -u harness/{PREFIX}/check.py check
      - name: Seal every member including any actual failure diagnostics
        if: always()
        run: python3 -I -u harness/{PREFIX}/check.py manifest
      - name: Preserve exact sources objects reports and raw command streams
        if: always()
        uses: actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02
        with:
          name: e1191-fixed-width-026b-{expr("github.run_id")}-{expr("github.run_attempt")}
          path: result/
          if-no-files-found: error
"""
(OUT / "prepared-workflow.yml").write_text(workflow)
manifest = {
    k: copy.deepcopy(old_manifest[k]) for k in [
        "session_id", "baseline_commit", "formal_conjectures_commit", "mathlib_commit",
        "lean_version", "lean_commit", "lean_archive_sha256", "lean_archive_bytes",
        "formal_manifest_sha256", "package_revisions", "executable_sha256",
        "source_extraction_command", "attribution",
    ]
}
manifest.update({
    "status": "SOURCE_FROZEN_NATIVE_VERIFICATION_PENDING",
    "scope": scope,
    "registered_H2_proved": False,
    "root_proved": False,
    "stock_verdict": None,
    "new_claim_commit": CLAIM,
    "dependency_provenance_sha256": sha((OUT / "dependency-provenance.json").read_bytes()),
    "source_inventory_sha256": sha(inventory_file.read_bytes()),
    "driver_sha256": sha((OUT / "check.py").read_bytes()),
    "workflow_sha256": sha((OUT / "prepared-workflow.yml").read_bytes()),
    "accepted_baseline": reference,
    "sources": sources,
    "audit_names": audit_names,
    "canonical_snapshot": {
        "repository": "lefttosolve2/open-math-agents",
        "commit": "3ecd21619b072e5324b29560107d5b11bea4fb64",
        "observation_source": "227-check native input/tools audit immediately before PR293487",
        "canonical_lookup_in_this_workflow": False,
        "registered_stock_checker_run": False,
    },
    **counts,
})
write_json(OUT / "source-bindings.json", manifest)

derived_ast = ast.parse(driver)
derived_functions = {
    n.name: ast.get_source_segment(driver, n)
    for n in derived_ast.body if isinstance(n, ast.FunctionDef)
}
assert all(derived_functions[n] == functions[n] for n in unchanged)
assert derived_functions["setup"].replace("e1191-fixed-width-026b-runtime", "e1191-late-annular-026b-runtime") == functions["setup"]
assert derived_functions["check"].replace(
    "each of 12 actual target modules; not a replay of the full Mathlib import closure",
    "each of 31 actual target modules; not a replay of the full Mathlib import closure",
) == functions["check"]
report = {
    "session_id": SESSION,
    "claim_commit": CLAIM,
    "source_status": "PREPARED_NOT_COMPILED",
    "upstream_submission": False,
    "old_driver_sha256": sha((OLD / "check.py").read_bytes()),
    "new_driver_sha256": sha((OUT / "check.py").read_bytes()),
    "preserved_verbatim_functions": unchanged,
    "setup_delta": "runtime directory name only; inverse byte comparison passed",
    "check_delta": "reported target count31 to12 only; inverse byte comparison passed",
    "inventory_verbatim": inventory_file.read_bytes() == (OLD / "source_inventory.py").read_bytes(),
    "accepted_first10_rows_unchanged": sources[:10] == accepted["sources"][:10],
    "complete_topological_closure": modules,
    "counts": counts,
    "driver_python_syntax": "PASS",
    "activation": "Only later installation of exact prepared workflow triggers a run; source freeze alone is inert.",
    "packet_files": [
        {"path": p.name, "bytes": p.stat().st_size, "sha256": sha(p.read_bytes()), "git_blob": blob(p.read_bytes())}
        for p in sorted(OUT.iterdir()) if p.is_file() and p.name != "preparation-summary.json"
    ],
}
write_json(OUT / "preparation-summary.json", report)
print(json.dumps({"status": "PREPARED_NOT_COMPILED", "counts": counts, "driver_sha256": report["new_driver_sha256"], "files": report["packet_files"]}, indent=2))
