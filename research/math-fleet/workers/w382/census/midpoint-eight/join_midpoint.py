"""Join the 32 original midpoint case proofs with a single pinned native Lean compiler."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import zipfile

HERE = Path(__file__).resolve().parent
WORKER = HERE.parents[1]
sys.path.insert(0, str(WORKER / "census"))
from native_project import configure

REPOSITORY = "tharunekam/math-work"
OLD_RUN = 47688262062
NEW_RUN = 47782473177
POSITIVE = {951,1851,1902,2875,2931,2967,3387,3435,3513,3527,3531,3534,3643,3694,3702,3741,3790,3804}
EXPORTS = ["right_at_most_seven", "both_at_most_seven"]


def api(path):
    return json.loads(subprocess.check_output(["gh","api","repos/"+REPOSITORY+"/"+path]))


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def get_archive(build, record, run_sha, job, stock, version):
    core = record["core"]
    positive = core in POSITIVE
    run = NEW_RUN if positive else OLD_RUN
    artifact = record["artifact"]
    expected_name = ("midpoint-exclusion-"+str(core)+"-"+run_sha if positive
                     else "central-resolution-"+str(core))
    assert artifact["name"] == expected_name
    assert job["status"] == "completed" and job["conclusion"] == "success", job["id"]
    assert job["head_sha"] == run_sha and job["run_id"] == run
    assert re.fullmatch(r".*\("+str(core)+r"\)", job["name"]), job["name"]
    module = "MidpointExcluded"+str(core) if positive else "CentralRef"+str(core)+"Physical"
    with tempfile.NamedTemporaryFile(dir=build.parent, suffix=".zip") as stream:
        subprocess.run(["gh","api","repos/"+REPOSITORY+"/actions/artifacts/"
                        +str(artifact["id"])+"/zip"], stdout=stream, check=True)
        stream.flush()
        archive_path = Path(stream.name)
        sha = digest(archive_path)
        assert sha == artifact["sha256"] and archive_path.stat().st_size == artifact["size_in_bytes"]
        with zipfile.ZipFile(archive_path) as z:
            members = set(z.namelist())
            assert len(members) == len(z.infolist())
            receipt_name = module+("-receipt.json" if positive else ".json")
            receipt = json.loads(z.read(receipt_name))
            assert receipt["exit_status"] == 0 and receipt["compiler"] == version
            assert receipt["core"] == core and int(receipt["run"]) == run
            assert receipt["worker" if positive else "source"] == run_sha
            theorem = ("Erdos142Interval90.MidpointEight.Proved" if positive
                       else "Erdos142Interval90.CentralRef")+str(core)+".excluded"
            assert theorem in receipt["axioms"] and set(receipt["axioms"][theorem]) <= stock.ALLOWED
            if not positive:
                assert receipt == record["receipt"]
            reached = set()
            pending = [module]
            while pending:
                name = pending.pop()
                if name in reached or name == "Std":
                    continue
                reached.add(name)
                if name+".lean" not in members:
                    # Older case archives retained only the generated case-specific closure.
                    assert not positive and not name.startswith("CentralRef"), name
                    continue
                for suffix in (".lean", ".olean", ".olean.private", ".olean.server"):
                    key = name+suffix
                    if key not in members:
                        assert suffix not in (".lean", ".olean"), key
                        continue
                    dst = build/key
                    if dst.exists():
                        # A common module must have the same proof source and compiled object.
                        with z.open(key) as archived:
                            assert hashlib.file_digest(archived, "sha256").hexdigest() == digest(dst), key
                    else:
                        with z.open(key) as archived, dst.open("wb") as target:
                            while block := archived.read(1048576):
                                target.write(block)
                pending.extend(stock.imports(build/(name+".lean")))
    return {"core":core, "module":module, "theorem":theorem, "artifact":artifact["id"],
            "job":job["id"], "original_run":run, "zip_sha256":sha,
            "source_sha256":digest(build/(module+".lean")), "object_sha256":digest(build/(module+".olean"))}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build",type=Path)
    parser.add_argument("prior",type=Path)
    parser.add_argument("compiler",type=Path)
    args=parser.parse_args()
    build=args.build.resolve()
    build.mkdir(parents=True,exist_ok=True)
    assert not any(build.iterdir())
    stock,version,_=configure(build,args.prior.resolve(),args.compiler.resolve())
    old=json.loads((WORKER/"checker/central-resolution-original/47688262062/manifest.json").read_bytes())
    assert old["compiler"] == version and old["original_run_id"] == OLD_RUN
    old_cases=[r for r in old["results"] if r["core"] is not None]
    assert len(old_cases) == 14 and len({r["core"] for r in old_cases} | POSITIVE) == 32
    cases=[]
    for run in (NEW_RUN,OLD_RUN):
        prefix="actions/runs/"+str(run)
        original=api(prefix)
        if run == NEW_RUN:
            assert original["path"] == ".github/workflows/w382-midpoint-catalogues.yml"
            assert original["head_sha"] == "d8c403d65a5f525b0633400eb830d51c143d11e9"
            expected=sorted(POSITIVE)
        else:
            assert original["head_sha"] == old["original_source"]
            expected=sorted(r["core"] for r in old_cases)
        head=original["head_sha"]
        jobs=api(prefix+"/jobs?per_page=100")["jobs"]
        artifacts=api(prefix+"/artifacts?per_page=100")["artifacts"]
        for core in expected:
            job,=[j for j in jobs if j["name"].endswith("("+str(core)+")")]
            name=("midpoint-exclusion-"+str(core)+"-"+head if run==NEW_RUN else "central-resolution-"+str(core))
            asset,=[a for a in artifacts if a["name"] == name and not a["expired"]]
            assert asset["digest"].startswith("sha256:")
            metadata={"name":name,"id":asset["id"],"sha256":asset["digest"][7:],
                      "size_in_bytes":asset["size_in_bytes"]}
            if run==OLD_RUN:
                row,=[r for r in old_cases if r["core"]==core]
                assert all(row["artifact"][key]==value for key,value in metadata.items())
                assert row["job_id"] == job["id"]
            else:
                row={"core":core,"artifact":metadata}
            cases.append(get_archive(build,row,head,job,stock,version))
            print("W382_MIDPOINT_IMPORT "+json.dumps(cases[-1]),flush=True)
    roots=[HERE,WORKER/"boundary",WORKER/"lean",WORKER/"census",
           WORKER/"census/sharp-fibres",WORKER/"census/balanced21/border-kernel"]
    visited=set()
    def ensure(name):
        if name=="Std" or name in visited:
            return
        visited.add(name)
        source=build/(name+".lean")
        if not source.is_file():
            if name in stock.BASE:
                _,data=stock.pinned_input(name,args.prior.resolve())
            else:
                choices=[root/source.name for root in roots if (root/source.name).is_file()]
                assert choices, name
                data=choices[0].read_bytes()
                assert all(p.read_bytes()==data for p in choices),name
            source.write_bytes(data)
        for dep in stock.imports(source):
            ensure(dep)
        if not source.with_suffix(".olean").is_file():
            stock.kernel(build,name)
    ensure("MidpointClosed")
    targets=[("MidpointClosed","Erdos142Interval90.MidpointEight."+n) for n in EXPORTS]
    audited=stock.audit(build,"MidpointClosedAudit",targets)
    receipt={"source":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],
             "compiler":version,"original_cases":cases,"axioms":audited,
             "theorem_source_sha256":digest(build/"MidpointClosed.lean"),
             "theorem_object_sha256":digest(build/"MidpointClosed.olean"),"exit_status":0}
    (build/"MidpointClosed-receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print("W382_BILATERAL_MIDPOINT "+json.dumps(receipt),flush=True)


if __name__=="__main__":
    main()
