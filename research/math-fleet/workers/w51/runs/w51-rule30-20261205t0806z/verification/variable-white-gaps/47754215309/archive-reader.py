"""Validate the original successful source, raw output, objects and axiom reports."""
from pathlib import Path, PurePosixPath
import base64
import hashlib
import json
import re
import sys
import zipfile

manifest, archive, output = map(Path, sys.argv[1:])
s = json.loads(manifest.read_bytes())
output.mkdir(exist_ok=True, parents=True)
sha = lambda data: hashlib.sha256(data).hexdigest()
def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

assert archive.stat().st_size == s["size"] and sha(archive.read_bytes()) == s["zip_sha256"]
with zipfile.ZipFile(archive) as z:
    names = z.namelist()
    assert len(names) == len(set(names)) == s["original_member_count"]
    assert all(not PurePosixPath(n).is_absolute() and ".." not in PurePosixPath(n).parts for n in names)
    assert z.testzip() is None
    index = {n: sha(z.read(n)) for n in names}
    checker = json.loads(z.read("checker.json"))
    version = z.read("version.txt").decode().strip()
    assert s["version"] in version and s["compiler"] in version
    assert checker["lean"] == version and checker["source"] == s["source"] and checker["sponsor"] == s["sponsor"]
    assert [item["module"] for item in checker["records"]] == list(s["modules"])
    worker = "W51SponsorVariableGaps"
    for result in checker["records"]:
        module = result["module"]
        source = z.read(module + ".lean")
        out = z.read(module + ".stdout")
        err = z.read(module + ".stderr")
        obj = z.read(module + ".olean")
        assert not err and obj and result["exit"] == 0 and result["passed"] is True and not result["diagnostics"]
        assert result["command"] == ["lean","-j1","--json","-o",module+".olean",module+".lean"]
        assert blob(source) == result["source_blob"] == s["modules"][module]
        assert sha(source) == result["source_sha256"] and sha(out) == result["stdout_sha256"]
        assert sha(err) == result["stderr_sha256"] and sha(obj) == result["olean_sha256"] and len(obj) == result["olean_bytes"]
        lines = [json.loads(b) for b in out.splitlines() if b.strip()]
        assert all(m.get("severity") not in ("warning","error") for m in lines)
        if module == worker:
            axes = {}
            for m in lines:
                text = m.get("data","")
                free = re.fullmatch(r"'([^']+)' does not depend on any axioms", text, re.S)
                deps = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text, re.S)
                if free:
                    axes[free[1]] = []
                elif deps:
                    axes[deps[1]] = [name.strip() for name in deps[2].split(",")]
            assert set(axes) == set(s["worker_exports"]) and axes == result["axioms"]
            assert all(set(a) <= {"propext","Classical.choice","Quot.sound"} for a in axes.values())
            accepted = dict(result, compiler_version=version, raw_stdout_b64=base64.b64encode(out).decode(),
                            raw_stderr_b64=base64.b64encode(err).decode(), original_source=s["source"],
                            original_run=s["workflow_run"], original_job=s["job"], original_artifact=s["artifact"],
                            original_zip_sha256=s["zip_sha256"], original_member_count=len(names))
            (output/"worker.lean").write_bytes(source)
            (output/"worker.stdout").write_bytes(out)
            (output/"worker.stderr").write_bytes(err)
            (output/"worker.json").write_text(json.dumps(accepted, indent=2)+"\n")
            print("ORIGINAL_W51_VARIABLE_GAPS " + json.dumps(accepted,sort_keys=True), flush=True)
    (output/"archive-members.json").write_text(json.dumps(index,sort_keys=True,indent=2)+"\n")
    (output/"original-checker.json").write_bytes(z.read("checker.json"))
    print("ORIGINAL_ZIP_VERIFIED",len(names),s["zip_sha256"],flush=True)
