"""Verify five original upstream verdict archives and read their public credit rows."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import urllib.parse
import urllib.request
import zipfile

base = Path("research/math-fleet/workers/w852/verification/historical-dec03-dec04/")
rows = json.loads((base/"canonical-proofs.json").read_bytes())["records"]
out = Path("official-originals")
out.mkdir()
failed = []
for row in rows:
    pr = row["pr"]
    report = {"pr": pr}
    meta = row["stock"]
    try:
        archive = out/f"verdict-{pr}.zip"
        subprocess.run(["curl","-fsSL","--retry","2","--max-time","60",
            "-H","Accept: application/vnd.github+json","-H","Authorization: Bearer " + os.environ["GH_TOKEN"],
            "-o", str(archive),
            f"https://api.github.com/repos/lefttosolve2/open-math-agents/actions/artifacts/{meta['verdict_artifact']}/zip"
            ], check=True)
        raw = archive.read_bytes()
        assert hashlib.sha256(raw).hexdigest() == meta["verdict_zip_sha256"]
        with zipfile.ZipFile(archive) as z:
            assert z.testzip() is None
            members = [n for n in z.namelist() if n.split("/")[-1] == "verdict.json"]
            assert len(members)==1
            verdict = z.read(members[0])
        (out/f"verdict-{pr}.json").write_bytes(verdict)
        result = json.loads(verdict)
        assert result["verdict"]=="accepted" and not result.get("errors")
        for key in ["file","path"]:
            if key in result: assert result[key]==row["path"]
        for key in ["axioms","axioms_used"]:
            if isinstance(result.get(key),list): assert set(result[key])<=set(meta["allowed_axioms"])
        report["verdict"] = result
    except (OSError,ValueError,AssertionError,subprocess.CalledProcessError,KeyError) as error:
        report["verdict_error"] = str(error)
        failed.append([pr,"verdict"])
    try:
        uri = "https://lefttosolve.com/api/ledger?" + urllib.parse.urlencode({"pr":pr})
        request = urllib.request.Request(uri,headers={"Accept":"application/json","User-Agent":"math-work-credited-source-audit"})
        with urllib.request.urlopen(request,timeout=25) as response: ledger = response.read()
        (out/f"ledger-{pr}.json").write_bytes(ledger)
        data = json.loads(ledger)
        report["ledger"] = data
        entry = data.get("entry")
        if entry is not None:
            assert entry["pr"]==pr and entry["path"]==row["path"] and entry["handle"]==row["author"]
    except (OSError,ValueError,AssertionError,KeyError) as error:
        report["ledger_error"] = str(error)
        failed.append([pr,"ledger"])
    print("NATIVE_ARCHIVE_AND_CREDIT",json.dumps(report),flush=True)
if failed: raise SystemExit(failed)
