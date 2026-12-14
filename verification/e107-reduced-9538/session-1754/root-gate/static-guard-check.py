"""Pure preparation checks only. This script never enables a request or invokes Lean."""
import argparse
import importlib.util
import json
from pathlib import Path
import py_compile
import subprocess
import sys
import tempfile

args = argparse.ArgumentParser(description=__doc__)
args.add_argument("--evidence", type=Path, required=True)
args = args.parse_args()
directory = Path(__file__).resolve().parent
script = directory / "root-reuse-check.py"
bootstrap = directory / "bootstrap-runtime.py"
request = json.loads((directory / "request.json").read_text())
spec = importlib.util.spec_from_file_location("rootreuse", script)
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)

for path in ("../escape", "/absolute", "x/../../escape", "bad\0path", ""):
    try:
        module.relative(path)
    except ValueError:
        pass
    else:
        raise AssertionError("Unsafe relative path accepted")

names, audit = module.audit_source(request)
assert len(names) == 6
assert audit == (args.evidence / request["audit"]["source_path"]).read_bytes()
assert module.identity(audit) == {k: request["audit"][k] for k in ("bytes", "sha256", "git_blob")}
assert b"E107Copy91.Refuted" not in audit and b"all_refuted" not in audit
assert module.identity(bootstrap.read_bytes()) == {
    k: request["runtime_setup"]["recipe"][k] for k in ("bytes", "sha256", "git_blob")}

# Unit-only fixtures; they are not accepted result reports or genuine object bytes.
fixture = {"M.olean": {"sha256": "PRIMARY"}, "M.olean.hash": {"sha256": "CACHE"}}
assert module.loader_parts("M", fixture) == {"M.olean": {"sha256": "PRIMARY"}}
assert module.loader_parts("M", {"M.olean": fixture["M.olean"]}) == module.loader_parts("M", fixture)
for bad in ({"M.olean": {}, "M.olean.unreviewed": {}},
            {"M.olean": {}, "M.olean.server.hash": {}},
            {"M.olean": {}, "M.ir": {}},
            {"M.olean.hash": {}}):
    try:
        module.loader_parts("M", bad)
    except ValueError:
        pass
    else:
        raise AssertionError("Unreviewed or orphan object family entry accepted")
assert module.loader_parts("M", {"M.olean": {"sha256": "CHANGED"}}) != module.loader_parts("M", fixture)

before = json.loads(json.dumps(request))
derived = module.derive_request(before, "_run/runtime-setup/receipt.json", b"UNIT_ONLY")
assert before == request and before["runtime_setup"]["report"] is None
restored = json.loads(json.dumps(derived))
restored["runtime_setup"]["report"] = None
assert restored == request
assert derived["runtime_setup"]["report"] == dict(
    path="_run/runtime-setup/receipt.json", **module.identity(b"UNIT_ONLY"))
for path in ("../receipt.json", "_run/other.json"):
    try:
        module.derive_request(before, path, b"UNIT_ONLY")
    except ValueError:
        pass
    else:
        raise AssertionError("Unexpected dynamic request field path accepted")

origin = {"archive_sha256": "a" * 64, "summary_sha256": "b" * 64}
cohort = dict(schema="e107-reviewed-canonical-cohort-v2", complete=True, accepted=True,
              coherent_single_stock_prefix=True, stock_stage_accepted=True, runtime_spec_compatible=True,
              quadrant_artifact_sha256="c" * 64, runtime={}, runtime_recipe={},
              origin_binding=origin, stock_stage="UNIT_ONLY", canonical={})
try:
    module.validate_cohort(cohort, {"M": {}}, {"M": {"family": fixture}}, "c" * 64, {}, {}, origin)
except ValueError as error:
    assert "selected six families" in str(error)
else:
    raise AssertionError("Incompatible canonical cohort accepted")

with tempfile.TemporaryDirectory() as temporary:
    temp = Path(temporary)
    py_compile.compile(str(script), cfile=str(temp / "runner.pyc"), doraise=True)
    py_compile.compile(str(bootstrap), cfile=str(temp / "bootstrap.pyc"), doraise=True)
    disabled = json.loads(json.dumps(request))
    disabled["enabled"] = False
    for label, value, code, status in [
        ("disabled", disabled, 2, "DISABLED_UNBOUND"),
        ("schema", {"schema": "forged", "enabled": True}, 1, "REJECTED_OR_INCOMPLETE")]:
        request_path = temp / (label + ".json")
        request_path.write_text(json.dumps(value))
        output = temp / label
        argv = [sys.executable, str(script), "--request", str(request_path),
                "--evidence", str(temp), "--artifacts", str(temp), "--formal", str(temp),
                "--lean-bin", str(temp), "--output", str(output)]
        run = subprocess.run(argv, capture_output=True, text=True)
        assert run.returncode == code, (run.returncode, run.stdout, run.stderr)
        result = json.loads((output / "result.json").read_text())
        assert result["status"] == status and not result["complete"] and not result["commands"]
        assert (output / "provenance/request.json").read_bytes() == request_path.read_bytes()
        assert (output / "provenance/reviewed-request.json").read_bytes() == request_path.read_bytes()
        assert (output / "provenance/root-reuse-check.py").read_bytes() == script.read_bytes()
        assert result["controls"] == {"request": module.identity(request_path.read_bytes()),
                                     "reviewed_request": module.identity(request_path.read_bytes()),
                                     "verifier": module.identity(script.read_bytes())}
    no_setup = temp / "must-not-exist"
    run = subprocess.run([sys.executable, str(bootstrap), "--request", str(temp / "disabled.json"),
                          "--evidence", str(temp), "--formal", str(temp),
                          "--runtime-home", str(no_setup)], capture_output=True, text=True)
    assert run.returncode != 0 and not no_setup.exists() and not (temp / "_run").exists()

for name in ("root-reuse-check.py", "bootstrap-runtime.py", "request.json",
             "workflow-template.yml", "input-contract.md", "static-guard-check.py"):
    print(json.dumps(dict(name=name, **module.identity((directory / name).read_bytes()))))
print("Python syntax, six contracts, one-field derivation, exact loader-family projection, "
      "control capture and disabled/schema/path/cohort refusals passed; no Lean invocation.")
