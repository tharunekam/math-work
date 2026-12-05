"""Replay W116 stock archives from the pinned manifest and archive checkout."""
import argparse, base64, hashlib, io, json, zipfile
from pathlib import Path

def digest(data):
    return hashlib.sha256(data).hexdigest()

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--manifest", type=Path, required=True)
    p.add_argument("--stock", type=Path, required=True)
    p.add_argument("--archive-root", type=Path, required=True)
    a = p.parse_args()
    m, s = json.loads(a.manifest.read_text()), json.loads(a.stock.read_text())
    assert m["fork_head"] == s["fork_head"]
    assert m["upstream_base"] == s["sole_parent_and_checker_commit"]
    assert len(s["files"]) == len(m["files"]) == 5
    seen = set()
    result = []
    for f in s["files"]:
        raw = base64.b64decode((a.archive_root / f["durable_zip_base64_path"]).read_bytes())
        assert len(raw) == f["zip_bytes"] and digest(raw) == f["artifact_sha256"]
        with zipfile.ZipFile(io.BytesIO(raw)) as z:
            assert len(z.namelist()) == len(set(z.namelist())) == len(f["member_sha256"])
            assert set(z.namelist()) == set(f["member_sha256"])
            for name, h in f["member_sha256"].items():
                assert digest(z.read(name)) == h, name
            v = json.loads(z.read("verdict.json"))
            path = v["file"]
            assert path not in seen
            seen.add(path)
            entry = m["files"][path]
            candidate = z.read("candidate.lean")
            assert digest(candidate) == f["source_sha256"] == entry["sha256"]
            assert len(candidate) == f["source_bytes"] == entry["bytes"]
            assert hashlib.sha1(b"blob " + str(len(candidate)).encode() + b"\0" + candidate).hexdigest() == entry["blob"]
            assert digest(z.read("verdict.json")) == f["raw_verdict_sha256"] == entry["clean_stock"]["raw_verdict_sha256"]
            assert v == f["raw_verdict"] and v["target"] == f["exact_target"] == entry["lean_target"]
            assert v["verdict"] == "accepted" and v["ok"] and not v.get("errors")
            assert f["exit_code"] == 0 and z.read("exit-code.txt").strip() == b"0"
            assert set(f["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
            assert "sorryAx" not in v.get("log", "")
            result.append({"path": path, "source_sha256": digest(candidate), "target": v["target"], "members": len(z.namelist())})
    assert seen == set(m["files"])
    print(json.dumps(result, indent=2))

if __name__ == "__main__":
    main()
