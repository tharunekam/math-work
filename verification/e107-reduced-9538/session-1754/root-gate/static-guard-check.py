from pathlib import Path
import hashlib, importlib.util, json, py_compile, subprocess, sys, tempfile
d = Path("/workspace/scratch/dd8908015711/session1754")
script = d / "root-reuse-check.py"
py_compile.compile(str(script), doraise=True)
spec = importlib.util.spec_from_file_location("rootreuse", script)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
request = json.loads((d / "request.json").read_text())
for path in ("../escape", "/absolute", "x/../../escape", "bad\0path", ""):
    try:
        m.relative(path)
    except ValueError:
        pass
    else:
        raise AssertionError("unsafe path accepted")
names, audit = m.audit_source(request)
assert len(names) == 6 and audit == (d / "Audit.lean").read_bytes()
assert m.identity(audit) == {k: request["audit"][k] for k in ("bytes", "sha256", "git_blob")}
assert b"E107Copy91.Refuted" not in audit and b"all_refuted" not in audit
origin = {"archive_sha256": "a" * 64, "summary_sha256": "b" * 64}
# Deliberately incompatible unit fixture: no artifact or theorem acceptance.
cohort = dict(schema="e107-reviewed-canonical-cohort-v1", complete=True, accepted=True,
    coherent_single_stock_prefix=True, stock_stage_accepted=True, runtime_boundary_accepted=True,
    quadrant_artifact_sha256="c" * 64, runtime_setup_sha256="d" * 64,
    origin_binding=origin, stock_stage="TEST_ONLY", canonical={})
try:
    m.validate_cohort(cohort, {"Test": {"sha256": "1"}}, {"Test": {"family": {"Test.olean": {"sha256": "2"}}}},
                      "c" * 64, "d" * 64, origin)
except ValueError as error:
    assert "selected six families" in str(error)
else:
    raise AssertionError("incompatible canonical cohort was accepted")
with tempfile.TemporaryDirectory(dir=d) as td:
    t = Path(td)
    for label, value, rc, status in [
        ("disabled", request, 2, "DISABLED_UNBOUND"),
        ("schema", {"schema": "forged", "enabled": True}, 1, "REJECTED_OR_INCOMPLETE")]:
        p = t / (label + ".json")
        p.write_text(json.dumps(value))
        out = t / label
        argv = [sys.executable, str(script), "--request", str(p), "--evidence", str(t),
                "--artifacts", str(t), "--formal", str(t), "--lean-bin", str(t), "--output", str(out)]
        run = subprocess.run(argv, capture_output=True, text=True)
        assert run.returncode == rc, (run.returncode, run.stdout, run.stderr)
        result = json.loads((out / "result.json").read_text())
        assert result["status"] == status and not result["complete"] and not result["commands"]
        assert (out / "provenance/request.json").read_bytes() == p.read_bytes()
        assert (out / "provenance/root-reuse-check.py").read_bytes() == script.read_bytes()
        assert result["controls"] == {"request": m.identity(p.read_bytes()),
                                      "verifier": m.identity(script.read_bytes())}
for name in ["root-reuse-check.py", "request.json", "README.md", "static-guard-check.py"]:
    print(json.dumps(dict(name=name, **m.identity((d / name).read_bytes()))))
print("Python syntax, exact six-contract Audit, control provenance, disabled request, wrong schema, unsafe paths and canonical-family mismatch refusal passed; no Lean invocation.")
