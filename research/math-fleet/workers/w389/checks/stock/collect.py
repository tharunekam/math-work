"""Collect immutable accepted stock receipts for an exact W389 packet."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from zipfile import ZipFile

base = Path("research/math-fleet/workers/w389/checks/stock")
packet = json.loads((base / "sources.json").read_text())["sources"]
request = json.loads((base / "collection-request.json").read_text())
permitted = {
    "47534357955": ("3b7f1f240dc1376dab0fb8d0c332bcf8b8d712f3", "81f748601260a6b9b71ad1f7aabe89ae5bc82b8d"),
    "47537265465": ("c2fa84260f4470e6340106eabd4ddece5e00ddd8", "72b0f97d0723ed9afd3ead352e4435c33091d7d7"),
}
def api(path):
    return json.loads(subprocess.check_output(["gh", "api", "repos/tharunekam/math-work/" + path]))
for run in request["runs"]:
    commit, canonical = permitted[run]
    workflow = api("actions/runs/" + run)
    assert workflow["head_sha"] == commit and workflow["conclusion"] == "success"
    artifacts = api("actions/runs/" + run + "/artifacts")["artifacts"]
    assert len(artifacts) == 3
    roles = set()
    dest = base / run
    dest.mkdir(exist_ok=True)
    for item in artifacts:
        name = item["name"]
        member = "H1" if ".H1-" in name.split("H4.R1.H4.R1",1)[1] else "H2" if ".H2-" in name.split("H4.R1.H4.R1",1)[1] else "reducer"
        assert member not in roles
        roles.add(member)
        archive = dest / (member + ".zip")
        if not archive.exists() or hashlib.sha256(archive.read_bytes()).hexdigest() != item["digest"].split(":")[1]:
            with archive.open("wb") as output:
                subprocess.run(["gh", "api", "repos/tharunekam/math-work/actions/artifacts/" + str(item["id"]) + "/zip"], stdout=output, check=True)
        assert archive.stat().st_size == item["size_in_bytes"]
        report_path = dest / (member + ".json")
        subprocess.run([sys.executable, str(base / "verify_archive.py"), str(archive), str(base / "sources.json"), item["digest"], str(report_path)], check=True)
        report = json.loads(report_path.read_text())
        assert report["hashes"] == [canonical, "9097e2f90e66d2f6244209cb1c07f7120d17ec53", "0df444a360eaa60ab8c11dca51a86af692955474", commit]
        expected = next(path for path in packet if (path.startswith("reductions/") if member == "reducer" else path.endswith("."+member+".lean")))
        assert report["source"] == expected
        with ZipFile(archive) as z:
            if run == "47537265465":
                assert z.read("submission-commit.txt").decode().strip() == "d210a428f46e3b13963e6d224bcdbdf4aff0dd9d"
            (dest / (member + ".verdict.json")).write_bytes(z.read("verdict.json"))
        print(run, member, report["target"], report["axioms"], report["source_sha256"], flush=True)
    assert roles == {"reducer", "H1", "H2"}
