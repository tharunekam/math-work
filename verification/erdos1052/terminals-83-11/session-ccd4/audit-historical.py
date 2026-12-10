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
        if i.is_dir():
            assert i.file_size == 0
            continue
        assert i.file_size < 100_000_000
        raw = z.read(i)
        entries.append({"path": i.filename, "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()})
        if not i.filename.endswith(".json"):
            continue
        try:
            v = json.loads(raw)
        except (ValueError, UnicodeDecodeError):
            continue
        if not isinstance(v, dict) or v.get("target") not in needed or v.get("verdict") != "accepted":
            continue
        f = needed[v["target"]]
        assert f["path"] not in verdicts
        assert v["ok"] is True and v["errors"] == []
        assert v["theorem"] == "OMA.solution" and v["file"] == f["path"] and v["imports"] == f["module"]
        parts = re.split(r"(?m)^OMA_AUDIT_[0-9a-f]{32}$", v["log"])
        assert len(parts) == 2, v
        report = " ".join(parts[-1].split())
        match = re.fullmatch(r"'OMA\.solution' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", report)
        assert match, report
        axioms = {x.strip() for x in (match[1] or "").split(",") if x.strip()}
        assert axioms <= {"propext", "Classical.choice", "Quot.sound"}
        folder = i.filename.rsplit("/", 1)[0] + "/" if "/" in i.filename else ""
        command_raw = z.read(folder + "checker-command.json")
        command = json.loads(command_raw)
        assert command["exit"] == 0
        assert command["command"][:3] == ["bash", "tools/check.sh", f["path"]]
        assert len(command["command"]) == 4
        assert command["command"][3].replace("\\", "/").rsplit("/", 1)[-1] == "verdict.json"
        provenance_raw = z.read(folder + "provenance.json")
        provenance = json.loads(provenance_raw)
        assert provenance["target"] == f["path"].removeprefix("proofs/").removesuffix(".lean")
        assert provenance["base"] == request["historical"]["base"]
        assert provenance["commit"] == request["historical"]["candidate"]
        assert provenance["sha256"] == f["sha256"] and provenance["accepted"] is True
        assert request["lean"] in provenance["lean"] and "4.33.1" in provenance["lean"]
        submitted = z.read(folder + "submitted.lean")
        assert hashlib.sha256(submitted).hexdigest() == f["sha256"]
        sources[f["path"]] = {"archive_member": folder + "submitted.lean", "sha256": f["sha256"]}
        (out / ("verdict-" + str(f["case"]) + ".json")).write_bytes(raw)
        (out / ("command-" + str(f["case"]) + ".json")).write_bytes(command_raw)
        (out / ("provenance-" + str(f["case"]) + ".json")).write_bytes(provenance_raw)
        verdicts[f["path"]] = {"archive_member": i.filename, "verdict_sha256": hashlib.sha256(raw).hexdigest(), "target": v["target"], "axioms": sorted(axioms), "exit": 0, "candidate": provenance["commit"]}
assert set(sources) == {f["path"] for f in request["files"]}, sources
assert set(verdicts) == set(sources), verdicts
report = {"historical_only": True, "artifact": request["historical"], "sources": sources, "verdicts": verdicts, "members": entries}
(out / "authenticated.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
print("CCD4_HISTORICAL_ARTIFACT_AUTHENTICATED " + json.dumps(report))
