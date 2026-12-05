"""Write the evidence-branch release for the complete original retained-six arithmetic run."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import tempfile
from zipfile import ZipFile

REPO = "tharunekam/math-work"
RUN = 47532156074
HEAD = "67bc4c279e52986e3c5430379f66064581b7a1ee"
BANDS = [(5359,5376),(5377,5395),(5396,5414),(5415,5433),(5434,5451),(5452,5469)]


def api(path):
    return json.loads(subprocess.check_output(["gh","api",f"repos/{REPO}/actions/"+path]))


def verified_archive(artifact, first, last, dest):
    with dest.open("wb") as out:
        subprocess.run(["gh","api",f"repos/{REPO}/actions/artifacts/{artifact['id']}/zip"],stdout=out,check=True)
    checksum=sha256(dest.read_bytes()).hexdigest()
    if checksum!=artifact["digest"].removeprefix("sha256:"):
        raise ValueError("downloaded numerical archive SHA-256 differs from GitHub")
    with ZipFile(dest) as z:
        members=[name for name in z.namelist() if not name.endswith("/")]
        flat={Path(p).name:p for p in members}
        if len(flat)!=len(members):
            raise ValueError("duplicate basenames in retained numerical artifact")
        manifest=json.loads(z.read(flat["sources.json"]))
        if (manifest["first"],manifest["last"])!=(first,last):
            raise ValueError("retained interval mismatch")
        for name,digest in manifest["source_sha256"].items():
            if not re.fullmatch(r"[A-Za-z][A-Za-z0-9]*\.lean",name) or sha256(z.read(flat[name])).hexdigest()!=digest:
                raise ValueError("ordinary checked-source identity mismatch: "+name)
        log=z.read(flat["complete-kernel.log"]).decode()
    if "Lean (version 4.33.1," not in log or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in log:
        raise ValueError("compiler receipt differs from the pinned toolchain")
    expected=f"{last-first+1} rooted numerical certificates check; exit status 0"
    if expected not in log:
        raise ValueError("missing completed interval summary")
    axioms={item.strip() for match in re.finditer(r"depends on axioms: \[([^\]]*)\]",log)
            for item in match.group(1).split(",") if item.strip()}
    if axioms-{"propext","Classical.choice","Quot.sound"}:
        raise ValueError("unapproved axiom in original numerical receipt")
    for i in range(first,last+1):
        if f"ProjectionNumeric{i}.lean" not in manifest["source_sha256"]:
            raise ValueError("missing numerical interface source")
        for kind in ["singles","pairs"]:
            if f"ProjectionNumeric.R{i}.{kind}' depends on axioms:" not in log:
                raise ValueError("unreported numerical theorem at root "+str(i))
    return checksum


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("output",type=Path)
    args=ap.parse_args();root=Path(__file__).resolve().parent
    run=api(f"runs/{RUN}")
    if run["head_sha"]!=HEAD or run["status"]!="completed" or run["conclusion"]!="success":
        raise SystemExit("The pinned six-interval numerical run has not completed successfully.")
    jobs=api(f"runs/{RUN}/jobs?per_page=100")["jobs"]
    artifacts=api(f"runs/{RUN}/artifacts?per_page=100")["artifacts"]
    numeric=[]
    with tempfile.TemporaryDirectory() as temp:
        for first,last in BANDS:
            name=f"w50-kept-six-{first}-{last}"
            matches=[a for a in artifacts if a["name"]==name and not a["expired"]]
            completed=[j for j in jobs if j["name"]==f"arithmetic ({first}, {last})" and j["conclusion"]=="success"]
            if len(matches)!=1 or len(completed)!=1:
                raise ValueError("missing unique successful job and artifact for "+name)
            a=matches[0]
            digest=verified_archive(a,first,last,Path(temp)/"numerical.zip")
            numeric.append({"id":a["id"],"name":name,"digest":digest,"job":completed[0]["id"],
                            "bytes":a["size_in_bytes"],"first":first,"last":last})
    record={"retained":[5359,5469],"numeric":numeric,"parents":[{"run":RUN,"head":HEAD,"kind":"numeric"}]}
    record.update(json.loads((root/"kept-six-original-verified-inputs.json").read_text()))
    if args.output.exists():
        existing=json.loads(args.output.read_text())
        equivalent=sorted(existing.get("numeric",[]),key=lambda a:a["first"])==numeric
        for name in ["retained","support_mode","support","required_pages","window_source_sha256"]:
            equivalent=equivalent and existing.get(name)==record[name]
        if not equivalent:
            raise SystemExit("The existing release identifies a different artifact set.")
        print("The existing release already records these 111 verified roots.")
        return
    args.output.parent.mkdir(exist_ok=True,parents=True)
    with args.output.open("x") as out:
        out.write(json.dumps(record,indent=2)+"\n")
    print(f"{len(numeric)} independently audited numerical archives and {len(record['support'])} original support archives")


if __name__=="__main__":
    main()
