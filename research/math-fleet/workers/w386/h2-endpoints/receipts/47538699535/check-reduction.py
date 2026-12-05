"""Validate the first stock-verifier artifact of the four-endpoint split."""
from hashlib import sha1, sha256
from pathlib import Path
from zipfile import ZipFile
import json
import re

root = Path(__file__).resolve().parent
archive = root/"reduction.zip"
digest = sha256(archive.read_bytes()).hexdigest()
assert digest == "54cf93bfa69b724aefc86cee542dbdbaed9c56b9ec783b98841e96497c9ac9a1"
with ZipFile(archive) as z:
    assert z.testzip() is None and len(z.namelist()) == len(set(z.namelist()))
    hashes = dict(line.split("  ./",1)[::-1] for line in z.read("SHA256SUMS").decode().splitlines())
    assert set(hashes) == set(z.namelist()) - {"SHA256SUMS"}
    assert all(sha256(z.read(n)).hexdigest() == h for n,h in hashes.items())
    verdict = json.loads(z.read("verdict.json"))
    lint = json.loads(z.read("lint.json"))
    binding = json.loads(z.read("binding.json"))
    src = z.read("submission.lean")
    path = verdict["file"]
    assert src == z.read("submitted/"+path)
    input = binding["inputs"][path]
    assert input["bytes"] == len(src) and input["sha256"] == sha256(src).hexdigest()
    assert input["blob"] == sha1(b"blob "+str(len(src)).encode()+b"\0"+src).hexdigest()
    assert input["blob"] == "87728e903a44dbb505e41b97e1339ab137da0e28"
    assert binding["source_commit"] == "72db4bb54bfb9d6301a1e334bfd06f79b3a4809e"
    assert binding["staged_diff"] == ["A\t"+path]
    assert binding["case"] == "reduction" and binding["canonical"] == "3f0feb4485c53c87a1efa01b2f39b57bd358a0db"
    assert z.read("job-state.txt").strip() == b"success"
    assert z.read("checker.exit").strip() == z.read("lint.exit").strip() == b"0"
    assert z.read("run-url.txt").decode().strip().endswith("/47538699535/attempts/1")
    assert verdict["verdict"] == "accepted" and verdict["ok"] and not verdict["errors"] and lint["ok"]
    assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in z.read("lean-version.txt").decode()
    assert len(verdict["hypotheses"]) == 4
    axioms = re.findall(r"depends on axioms: \[([^\]]+)\]",verdict["log"])
    assert len(axioms)==1 and set(a.strip() for a in axioms[0].split(","))=={"propext","Classical.choice","Quot.sound"}
    warnings = [s for s in verdict["log"].splitlines() if "warning:" in s]
    assert len(warnings)==1 and "module docstring" in warnings[0]
    receipt = dict(run=47538699535, job=145731839846, artifact=15945770208, archive_sha256=digest,
                   checked_archive_members=len(z.namelist()), accepted=True, target=verdict["target"],
                   theorem=verdict["theorem"], source=path, source_commit=binding["source_commit"],
                   input=input, canonical=binding["canonical"], hypotheses=len(verdict["hypotheses"]),
                   warnings=warnings, axioms=[v.strip() for v in axioms[0].split(",")],
                   scope="Stock acceptance of the case split. Each of the four hypotheses has its own proof job.")
    (root/"reduction-verdict.json").write_bytes(z.read("verdict.json"))
(root/"reduction-audit.json").write_text(json.dumps(receipt,indent=2)+"\n")
