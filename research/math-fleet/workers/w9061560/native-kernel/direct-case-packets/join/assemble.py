"""Join the four actual Green cases after their original kernel artifacts exist."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys
import tarfile
import zipfile

RUN = 47882650908
REV = "e642a2bb8afa2bb93766a9ea7b96a44f9b348a00"
JOBS = {1:146851214100, 2:146851214709, 4:146851214839}
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
WHITELIST = {"propext", "Classical.choice", "Quot.sound"}
FINAL = "OMA.GreenP110Whole.complete"
ROOT = "GreenP110Complete"
NAME = re.compile(r"[A-Za-z][a-zA-Z0-9_]*")
AXIOMS = re.compile(r"'([^'\n]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def file_digest(path):
    with path.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def api(suffix):
    return json.loads(subprocess.check_output(["gh", "api", "repos/tharunekam/math-work/" + suffix]))


def write_json(path, value):
    path.write_text(json.dumps(value, sort_keys=True, indent=2) + "\n", encoding="utf8")


def audit(stdout, stderr, declarations):
    text = stdout.decode("utf8")
    require(not stderr.strip(), "Compiler stderr: " + stderr.decode("utf8")[-1400:])
    items = [(m[1], [c.strip() for c in (m[2] or "").split(",") if c.strip()]) for m in AXIOMS.finditer(text)]
    result = dict(items)
    require(not AXIOMS.sub("", text).strip() and len(result)==len(items) and set(result)==set(declarations),
            "Unrecognized output or missing declaration: " + text[-1600:])
    require(all(set(values)<=WHITELIST for values in result.values()), "Unexpected axioms")
    return result


def run_lean(work, evidence, name, wanted, suffix=""):
    cmd = ["lean", "-j1", "-DwarningAsError=true", "-o", name + ".olean", name + ".lean"]
    env = dict(os.environ, LEAN_PATH=str(work))
    result = subprocess.run(cmd, cwd=work, env=env, capture_output=True, timeout=2400)
    stem = name + suffix
    (evidence / (stem + ".stdout")).write_bytes(result.stdout)
    (evidence / (stem + ".stderr")).write_bytes(result.stderr)
    receipt = dict(command=cmd, exit_status=result.returncode, source=file_digest(work/(name+".lean")))
    write_json(evidence/(stem+".json"), receipt)
    require(result.returncode==0, str(receipt) + (result.stdout+result.stderr).decode("utf8")[-1800:])
    receipt.update(axioms=audit(result.stdout, result.stderr, wanted), olean=file_digest(work/(name+".olean")))
    write_json(evidence/(stem+".json"), receipt)
    return receipt


def read_case(role, pin, job, case, work, evidence, graph, declarations):
    require(job["id"]==JOBS[role] and job["name"]==f"Verify every original guard and assemble the H{role} theorem" and
            job["conclusion"]=="success" and job["status"]=="completed", "Original case job is not successful")
    require(set(pin)=={"id","sha256"} and type(pin["id"]) is int and
            re.fullmatch("[0-9a-f]{64}",pin["sha256"]), "Missing original artifact binding")
    meta = api(f"actions/artifacts/{pin['id']}")
    require(meta["id"]==pin["id"] and meta["workflow_run"]["id"]==RUN and meta["workflow_run"]["head_sha"]==REV and
            meta["name"]==f"w9061560-direct-case-H{role}-{REV}-1" and not meta["expired"] and
            meta["digest"]=="sha256:"+pin["sha256"], "Original artifact metadata changed")
    archive=evidence/f"H{role}.zip"
    with archive.open("wb") as out:
        subprocess.run(["gh","api",f"repos/tharunekam/math-work/actions/artifacts/{pin['id']}/zip"],stdout=out,check=True)
    require(archive.stat().st_size==meta["size_in_bytes"] and file_digest(archive)==pin["sha256"], "Original ZIP bytes differ")
    with zipfile.ZipFile(archive) as z:
        require(len(z.namelist())==len(set(z.namelist())), "Duplicate ZIP member")
        inv=json.loads(z.read("inventory.json"))
        summary=json.loads(z.read("summary.json"))
        hashes=case["file_hashes"]
        require(inv["source_modules"]==hashes and set(inv["graph"])==set(hashes) and set(inv["declarations"])==set(hashes)
                and inv["groups"]==case["shards"] and all(NAME.fullmatch(n) for n in hashes), "Incomplete original inventory")
        require(summary["status"]=="PASSED" and summary["github_sha"]==REV and summary["compiler_revision"]==LEAN and
                summary["theorem"]==case["target"] and summary["upstream_type"]==case["original_target"] and
                summary["original_git"]==case["single_source_git"] and summary["checked_modules"]==len(hashes) and
                summary["checked_original_guards"]==inv["guards"]==case["guards"], "Wrong original case theorem")
        tarpath=evidence/f"H{role}.tar.gz"
        with z.open("verified-modules.tar.gz") as src,tarpath.open("wb") as out:
            import shutil
            shutil.copyfileobj(src,out)
        require(file_digest(tarpath)==summary["source_and_olean_archive_sha256"], "Wrong original module tarball")
        with tarfile.open(tarpath,"r:gz") as files:
            members=files.getmembers()
            require(len(members)==len(set(m.name for m in members)) and all(m.isfile() for m in members) and
                    {m.name for m in members}=={n+e for n in hashes for e in (".lean",".olean")},"Incomplete original module bundle")
            for n,h in hashes.items():
                row=json.loads(z.read(n+".json"))
                src=files.extractfile(n+".lean").read()
                obj=files.extractfile(n+".olean").read()
                output=audit(z.read(n+".stdout"),z.read(n+".stderr"),inv["declarations"][n])
                require(row["module"]==n and row["status"]=="KERNEL_ACCEPTED" and row["exit_status"]==0 and
                        row["axioms"]==output and row["source_sha256"]==h==digest(src) and row["olean_sha256"]==digest(obj),
                        "Original proof did not verify: "+n)
                target=work/(n+".lean")
                if target.exists():
                    require(n in graph and target.read_bytes()==src and graph[n]==inv["graph"][n] and declarations[n]==inv["declarations"][n],
                            "Conflicting module "+n)
                else:
                    target.write_bytes(src)
                    (work/(n+".olean")).write_bytes(obj)
                graph[n]=inv["graph"][n]
                declarations[n]=inv["declarations"][n]
        tarpath.unlink()
    write_json(evidence/f"matched-H{role}.json",dict(job=job["id"],artifact=meta["id"],digest=pin["sha256"],summary=summary))
    archive.unlink()


def rebuild_from_sources(work, evidence, graph, decls):
    complete=set()
    pending=set(graph)
    active={}
    with ThreadPoolExecutor(max_workers=3) as pool:
        while pending or active:
            for n in sorted(pending):
                if len(active)>=3:
                    break
                if set(graph[n])<=complete:
                    pending.remove(n)
                    active[pool.submit(run_lean,work,evidence,n,decls[n],"-rebuilt")]=n
            require(active,"Missing original source dependency")
            finished,_=wait(active,return_when=FIRST_COMPLETED)
            for f in finished:
                f.result()
                complete.add(active.pop(f))


def main():
    here=Path(__file__).resolve().parent
    case_dir=here.parent
    release=json.loads((case_dir/"release.json").read_bytes())
    pins=json.loads((here/"verified-case-artifacts.json").read_bytes())
    require(set(pins)=={str(i) for i in JOBS} and subprocess.check_output(["lean","--githash"],text=True).strip()==LEAN,"Compiler or artifact inventory mismatch")
    original=api(f"actions/runs/{RUN}")
    jobs=api(f"actions/runs/{RUN}/attempts/1/jobs?per_page=100")
    require(original["head_sha"]==REV and original["run_attempt"]==1 and original["conclusion"]=="success" and
            jobs["total_count"]==3 and {j["id"] for j in jobs["jobs"]}==set(JOBS.values()),"Three genuine kernel roles required")
    work,evidence=(Path(s).resolve() for s in sys.argv[1:3])
    work.mkdir()
    evidence.mkdir()
    graph={}
    decls={}
    for role,job_id in JOBS.items():
        job=next(j for j in jobs["jobs"] if j["id"]==job_id)
        read_case(role,pins[str(role)],job,release["case_inventories"][str(role)],work,evidence,graph,decls)
    warm=case_dir.parent/"portable-first-red-78"
    script=warm/"compose_h3.py"
    require(file_digest(script)=="5a3e737680548d4bfe69e0430eb4592982637635ba06a1bffa4da8ae5ba6f2d5" and file_digest(warm/"verified-four-artifacts.json")=="c37d930245f752aa0e925ab0e7dabf2673a48e9c46d22d5cd21a584627b8d0d0","H3 reconstruction inputs changed")
    hwork=evidence.parent/"warm-H3-work"
    hout=evidence.parent/"warm-H3-evidence"
    subprocess.run([sys.executable,str(script),str(hwork),str(hout),str(warm/"verified-four-artifacts.json")],check=True)
    h3=json.loads((hout/"summary.json").read_bytes())
    require(h3["status"]=="PASSED" and h3["target"]=="OMA.GreenP110Replay.H3_from_geometry" and
            h3["final"]["source_sha256"]=="6f100f5361e78e8ebdb56a8cd1b292e8850489a428f27d3b34dad0a84c11b99d" and
            h3["final"]["exit_status"]==0, "Reconstructed H3 result changed")
    write_json(evidence/"matched-H3.json",h3)
    for p in hwork.iterdir():
        if p.is_file() and "." in p.name and NAME.fullmatch(p.name.split(".",1)[0]):
            require(not (work/p.name).exists(), "Name collision with H3 "+p.name)
            os.link(p,work/p.name)
    for n,expected in {"GreenP110Endpoint":"3567c24f37faca0dd5ba13ee406e8dcb399b4768950282f92bd1ed34c313b3c6","GreenP110Complete":"99e1a2f1a256fa6331e9145fbcdf188530271a2332b9c17e7b22ae52770341cd"}.items():
        src=(here/(n+".lean")).read_bytes()
        require(digest(src)==expected,"Endpoint source changed")
        (work/(n+".lean")).write_bytes(src)
    def finish():
        run_lean(work,evidence,"GreenP110Endpoint",["OMA.GreenP110Cases.main"])
        return run_lean(work,evidence,ROOT,[FINAL])
    try:
        final=finish()
        route="original compiled case certificates"
    except ValueError as original_failure:
        write_json(evidence/"import-retry.json",{"first_error":str(original_failure)})
        rebuild_from_sources(work,evidence,graph,decls)
        final=finish()
        route="direct recompilation of every original case source"
    report=dict(status="KERNEL_ACCEPTED",theorem=FINAL,case_run=RUN,case_head=REV,route=route,
                compiler=subprocess.check_output(["lean","--version"],text=True).strip(),revision=LEAN,final=final,
                exact_registered_type_sha256="7697b910cdddc8b51488db5be2fa20da0aa2632fa9d18b516ba4d2c19f639512")
    write_json(evidence/"complete.json",report)
    print(json.dumps(report,sort_keys=True),flush=True)


if __name__=="__main__":
    main()
