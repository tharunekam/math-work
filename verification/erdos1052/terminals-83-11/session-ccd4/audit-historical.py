"""Authenticate the existing exact-head receipt archive without executing its contents."""
import hashlib, json, re, sys, zipfile
from pathlib import Path

request = json.loads(Path(sys.argv[1]).read_bytes())
archive = Path(sys.argv[2])
out = Path(sys.argv[3])
out.mkdir(parents=True, exist_ok=True)
data = archive.read_bytes()
assert len(data) == request["historical"]["artifact_size"]
assert hashlib.sha256(data).hexdigest() == request["historical"]["artifact_sha256"]
needed = {f["target"]: f for f in request["files"]}
sources = {}
verdicts = {}
entries = []
with zipfile.ZipFile(archive) as z:
    for i in z.infolist():
        assert not i.is_dir() or i.file_size == 0
        if i.is_dir():
            continue
        assert i.file_size < 100_000_000
        raw = z.read(i)
        entries.append({"path": i.filename, "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()})
        digest = hashlib.sha256(raw).hexdigest()
        for f in request["files"]:
            if digest == f["sha256"]:
                sources[f["path"]] = {"archive_member": i.filename, "sha256": digest}
        if not i.filename.endswith(".json"):
            continue
        try:
            v = json.loads(raw)
        except (ValueError, UnicodeDecodeError):
            continue
        if not isinstance(v, dict) or v.get("target") not in needed or v.get("verdict") != "accepted":
            continue
        f = needed[v["target"]]
        assert v["ok"] is True and v["errors"] == []
        assert v["theorem"] == "OMA.solution" and v["file"] == f["path"] and v["imports"] == f["module"]
        reports = re.findall(r"'OMA\.solution' depends on axioms: \[([^\]]*)\]", v["log"])
        assert reports, v["log"]
        for report in reports:
            assert {x.strip() for x in report.split(",") if x.strip()} <= {"propext", "Classical.choice", "Quot.sound"}
        (out / ("verdict-" + str(f["case"]) + ".json")).write_bytes(raw)
        verdicts[f["path"]] = {"archive_member": i.filename, "verdict_sha256": digest, "target": v["target"], "axioms": reports}
assert set(sources) == {f["path"] for f in request["files"]}, sources
assert set(verdicts) == set(sources), verdicts
report = {"historical_only": True, "artifact": request["historical"], "sources": sources, "verdicts": verdicts, "members": entries}
(out / "authenticated.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
print("CCD4_HISTORICAL_ARTIFACT_AUTHENTICATED " + json.dumps(report))
