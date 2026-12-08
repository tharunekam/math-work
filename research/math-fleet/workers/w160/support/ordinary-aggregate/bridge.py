"""Compose the 991 checked roots with the owner's successfully checked geometric router."""
import json
import os
from pathlib import Path
import re
import subprocess
from urllib.request import Request, urlopen
from zipfile import ZipFile

from native import ROOT, OBJECT, RESULT, PLAN, AXIOMS, restore_shards, build_all, compile_one, sha

OWNER_RUN = int(os.environ["ROUTER_RUN"])
API = "https://api.github.com/repos/tharunekam/math-work"
EXPECTED_FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
EXPECTED_MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
EXPECTED_COMPILER = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"


def github(path):
    req = Request(API+path,headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"})
    with urlopen(req,timeout=60) as r:
        return json.load(r)


def main():
    RESULT.mkdir(exist_ok=True)
    OBJECT.mkdir(exist_ok=True)
    restore_shards()
    remaining = ROOT/"downloads/w160-ordinary-joined/output"
    hashes = json.loads((remaining/"object-digests.json").read_bytes())
    for name,h in hashes.items():
        source = remaining/(name+".olean")
        assert sha(source.read_bytes()) == h
        source.replace(OBJECT/source.name)
    assert all((OBJECT/f"Root{n}.olean").is_file() for n in PLAN["roots"])
    run = github(f"/actions/runs/{OWNER_RUN}")
    assert run["status"]=="completed" and run["conclusion"]=="success", "await the successful owner router"
    artifacts = github(f"/actions/runs/{OWNER_RUN}/artifacts")["artifacts"]
    art, = [a for a in artifacts if a["name"].startswith("w160-full-face-fan-") and not a["expired"]]
    dest = ROOT/"router.zip"
    subprocess.run(["curl","-fsSL","--retry","3","--max-time","180","-H","@-",
                    "-o",str(dest),art["archive_download_url"]],check=True,input=("Authorization: Bearer "+os.environ["GH_TOKEN"]+"\n").encode())
    assert "sha256:"+sha(dest.read_bytes())==art["digest"] and dest.stat().st_size==art["size_in_bytes"]
    work = ROOT/"router-sources"
    work.mkdir()
    contents = {}
    with ZipFile(dest) as z:
        checks = dict((path,h) for h,path in (row.split("  ",1) for row in z.read("SHA256SUMS").decode().splitlines()))
        assert set(checks)==set(z.namelist())-{"SHA256SUMS"}
        for path,h in checks.items():
            assert sha(z.read(path)) == h
        geometry = json.loads(z.read("router-checks.json"))
        symmetry = json.loads(z.read("symmetry-checks.json"))
        assert geometry["passed"] and symmetry["passed"] and geometry["event"]==run["head_sha"]
        assert geometry["inputs"]["formal_commit"]==EXPECTED_FORMAL
        assert geometry["inputs"]["mathlib_commit"]==EXPECTED_MATHLIB
        assert EXPECTED_COMPILER in geometry["compiler"]
        assert "W160FifteenAssembly.sparse_of_991" in symmetry["axioms"]
        assert set(symmetry["axioms"]["W160FifteenAssembly.sparse_of_991"]) <= AXIOMS
        for p in checks:
            loc = Path(p)
            if loc.suffix!=".lean" or loc.parent.name not in {"sources","generated","symmetry-sources"}:
                continue
            n = loc.stem
            if n.startswith("Fresh") or n.startswith("Audit"):
                continue
            data = z.read(p)
            assert n not in contents or data == contents[n]
            contents[n] = data
    for n,source in contents.items():
        if n in PLAN["common"]:
            assert sha(source)==PLAN["source_sha256"][n], f"core definition changed for {n}"
        (work/(n+".lean")).write_bytes(source)
    geo = [n for n in contents if n not in PLAN["common"]]
    allnames = set(contents)
    deps = {n:[i for l in contents[n].decode().splitlines() if l.startswith("import ")
                 for i in l.split()[1:] if i in allnames] for n in geo}
    build_all(geo,work,deps,2)
    final = ROOT/"bundle/final"
    assemble = {p.stem for p in final.glob("*.lean")}
    deps = {n:[i for l in (final/(n+".lean")).read_text().splitlines() if l.startswith("import ")
                 for i in l.split()[1:] if i in assemble] for n in assemble}
    build_all(assemble,final,deps,2)
    target = "W160OriginalEvidence.ten_class_sparse_half"
    proof = "import OriginalTenClass\n#check "+target+"\n#print axioms "+target+"\n"
    (final/"FreshWholeTen.lean").write_text(proof)
    raw = compile_one("FreshWholeTen",final,False).decode()
    m = re.search(re.escape("'"+target+"' depends on axioms:")+r"\s*\[([^\]]*)\]",raw)
    assert m and set(v.strip() for v in m[1].split(","))<=AXIOMS
    verdict = dict(target=target,exit=0,lean_stdout=raw,owner_run=OWNER_RUN,owner_artifact=art["id"],
                   owner_artifact_sha256=art["digest"],cells=1006,ordinary=991,geometric=15)
    (RESULT/"complete-ten-class.json").write_text(json.dumps(verdict,indent=2)+"\n")
    print(json.dumps(verdict),flush=True)


if __name__ == "__main__":
    main()
