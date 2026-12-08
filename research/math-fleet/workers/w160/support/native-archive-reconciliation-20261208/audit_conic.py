"""Authenticate the three remaining ordinary native certificates and bind their weights to the mesh."""
from pathlib import Path
import hashlib
import json
import re
import sys
from zipfile import ZipFile

d = Path(sys.argv[1])
read = lambda p: json.loads((d/p).read_bytes())
sha = lambda b: hashlib.sha256(b).hexdigest()
info = read("cone-records.json")
prior = read("all-archives.json")
assert prior["authenticated_count"] == 988
unknown = set(prior["remaining"])
poly = read("polytope.json")
tri = read("triangulation.json")["simplices"]
assert sha((d/"polytope.json").read_bytes()) == prior["geometry_sha256"]["polytope.json"]
assert sha((d/"triangulation.json").read_bytes()) == prior["geometry_sha256"]["triangulation.json"]
packed = [sum((256*x) << (14*i) for i,x in enumerate(w)) for w in poly["vertices"]]
ledger = []
for group, run in enumerate(info["runs"]):
    archive = d / f"cone{group}.zip"
    assert archive.stat().st_size == run["bytes"]
    assert "sha256:" + sha(archive.read_bytes()) == run["digest"]
    with ZipFile(archive) as z:
        members = z.namelist()
        assert len(members) == len(set(members))
        checks = dict((p,h) for h,p in (row.split("  ",1) for row in z.read("SHA256SUMS").decode().splitlines()))
        assert set(checks) == set(members) - {"SHA256SUMS"}
        for path,digest in checks.items():
            assert sha(z.read(path)) == digest
        native = json.loads(z.read("verdict.json"))
        assert native["ok"] and not native["errors"] and native["run_commit"] == run["head"]
        assert "4.33.1" in native["compiler"] and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in native["compiler"]
        assert json.loads(z.read("actual-package-revisions.json"))["mathlib"] == "0df444a360eaa60ab8c11dca51a86af692955474"
        commands = json.loads(z.read("commands.json"))
        command = {c["label"]:c for c in commands}
        for c in commands:
            p = c["label"]
            assert c["exit_code"] == 0 and int(z.read(p+".exit")) == 0
            for stream in ["stderr","stdout"]:
                assert checks[p+"."+stream] == c[stream+"_sha256"]
        statuses = json.loads(z.read("module-statuses.json"))
        for module, status in statuses.items():
            assert status["ok"] and status["exit"] == 0
            assert checks["sources/"+module+".lean"] == status["source_sha256"]
            assert checks["objects/"+module+".olean"] == status["object_sha256"]
        roots = {}
        for key, root in native["per_root"].items():
            n = int(key)
            assert n in unknown and n in (310,370,696)
            unknown.remove(n)
            name = f"Root{n}"
            want = f"W160TenRoot{n}.sparse_root"
            actual_type = f"{want} : W160TenCover.Good W160Conic{n}.rootWeights"
            assert root["ok"] and len(root["declarations"]) == 1
            dec = root["declarations"][0]
            assert dec["actual_type"] == actual_type and dec["declaration"] == want
            assert set(dec["axioms"]) == {"propext","Classical.choice","Quot.sound"}
            fresh = "fresh-"+name
            output = z.read(fresh+".stdout").decode()
            messages = [json.loads(l) for l in output.splitlines() if l]
            assert all(m["severity"]=="information" for m in messages)
            assert {actual_type,dec["raw_axiom_report"]} <= {m["data"] for m in messages}
            geometry = z.read(f"sources/W160C{n}Charts.lean").decode()
            arr = re.search(r"^def rootWeights : Array ℕ := #\[([\d, ]+)\]$",geometry,re.M)
            assert arr and list(map(int,arr[1].split(","))) == [packed[i] for i in tri[n]]
            assert sha(z.read("sources/"+name+".lean")) == info["expected_sources"][key]["sha256"]
            roots[n] = dict(declaration=want,expected_type=actual_type,axioms=dec["axioms"],bound_vertices=10,
                            source_sha256=statuses[name]["source_sha256"],object_sha256=statuses[name]["object_sha256"],
                            exact_command=command[fresh]["argv"],exit=command[fresh]["exit_code"],stdout=output)
        ledger.append(dict(run=run["id"],job=run["job"],artifact=run["artifact_id"],digest=run["digest"],
                           archive_members=len(members),compiled_modules=len(statuses),commands=len(commands),roots=roots))
assert unknown == {204,205,281,289,313,332,516,531,542,547,604,642,644,648,685}
print(json.dumps(dict(individually_accepted=991,total=1006,exceptional=sorted(unknown),conic_archives=ledger),indent=2))
