"""Render a read-only second official check on a real one-file fork commit, after first acceptance.
No network or Git writes; never creates a branch, starts CI, or opens a PR.
"""
from pathlib import Path
import argparse,hashlib,json,re,runpy,shutil,zipfile
def need(v,msg):
    if not v: raise ValueError(msg)
def j(p):return json.loads(p.read_bytes())
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def write(p,o):p.write_text(json.dumps(o,indent=2)+"\n")
def sub(s,a,b):
    need(s.count(a)==1,"unexpected official template shape: "+a[:55]);return s.replace(a,b)
def gen(template,receipt,base_audit,new_sha,fork_branch,out,engine,first_run,first_head,artifact_id,artifact_sha256):
    def fullsha(x):return bool(re.fullmatch("[0-9a-f]{40}",x))
    need(fullsha(new_sha),"immutable fork commit required")
    need(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9/-]{0,110}",fork_branch),"invalid fork branch")
    need(not out.exists(),"use fresh output directory")
    m=j(template/"manifest.json");pf=m["candidate"];target=pf["path"];oldbase=m["base"]
    oldstem=template.name; stem="clean-fork-"+oldstem
    need(re.fullmatch(r"official-forest-v[0-9]+",oldstem),"wrong source packet")
    need(sha(engine)==m["shared_verify_sha256"],"unrecognized receipt parser")
    V=runpy.run_path(str(engine));need((receipt/"result.json").is_file() and (receipt/"verdict.json").is_file(),"preflight alone is not an official verdict");first=j(receipt/"result.json");v=j(receipt/"verdict.json")
    need(first.get("official_checked") is True and first.get("official_checker_exit_code")==0 and first.get("candidate")==pf,"no official acceptance of exact source")
    need(first.get("candidate_commit")==m["candidate_commit"] and first.get("upstream_commit")==oldbase and first.get("verdict_sha256")==sha(receipt/"verdict.json"),"first-check source/receipt mismatch")
    need(first_run.isdecimal() and artifact_id.isdecimal() and fullsha(first_head) and re.fullmatch("[0-9a-f]{64}",artifact_sha256),"supply real GitHub run and artifact identities")
    meta=j(receipt.parent/"root-review.json");independent=j(receipt.parent/"independent-audit.json");archive=receipt.parent/"artifact.zip"
    need(str(meta["artifact_id"])==artifact_id==str(independent["artifact_id"]) and str(meta["run_id"])==first_run==str(independent["run_id"])==str(first["run_id"]),"final artifact identity mismatch")
    need(sha(archive)==artifact_sha256==meta["sha256"]==independent["zip_sha256"] and archive.stat().st_size==meta["size"] and meta["archive_hash_verified"] is True,"final artifact digest mismatch")
    need(first_head==independent["run_head"]==first["github_workflow_commit"] and independent["official_checked"] is True,"independent final review missing")
    raw_names=("result.json","verdict.json","candidate.lean","official.stdout.log","official.stderr.log","workflow-outcomes.json","SHA256SUMS")
    with zipfile.ZipFile(archive) as z:
        need(len(z.namelist())==len(set(z.namelist())) and all(z.read(n)==(receipt/n).read_bytes() for n in raw_names),"extracted first receipt differs from the authenticated archive")
    need(independent["stage"]=="final" and independent["preparation_validated"] is True and independent["checker_exit_code"]==0 and independent["candidate_commit"]==m["candidate_commit"] and independent["upstream_commit"]==oldbase,"independent review is not for the final checked inputs")
    need(all(independent["verified_files"][n]==sha(receipt/n) for n in raw_names),"independent member hashes differ")
    outcomes=j(receipt/"workflow-outcomes.json")
    need(outcomes["github_sha"]==first_head and str(outcomes["run_id"])==first_run and outcomes["steps"]["verify"]=="success","first official workflow step did not pass")
    bound={"repository":"tharunekam/math-work","run_id":first_run,"run_head":first_head,"artifact_id":artifact_id,"sha256":artifact_sha256,"size":archive.stat().st_size,"raw_file_sha256":{n:sha(receipt/n) for n in raw_names}}
    need(sha(receipt/"candidate.lean")==pf["sha256"] and (receipt/"candidate.lean").stat().st_size==pf["bytes"],"first checked source mismatch")
    axioms=V["accepted_axioms"](v,m["expected_lint"],0);need(axioms==first["axioms"],"first axiom audit mismatch")
    a=j(base_audit);base=a["head"];need(fullsha(base) and base!=new_sha and a["all_match"] is True,"invalid fresh base")
    audit={x["path"]:x for x in a["audit"]};need(audit[target]["matches"] and audit[target]["observed"] is None and "404" in audit[target]["api_error"],"target not absent at fresh base")
    need(all(audit[p]["observed"]==h and audit[p]["matches"] for p,h in m["pinned_checker_tools"].items()),"changed upstream checker")
    cache=j(template/"canonical-cache.json");need(len(cache["entries"])==9 and all(audit[row["path"]]["observed"]==row["git_blob"] and audit[row["path"]]["matches"] for row in cache["entries"]),"changed ancestor")
    need(a.get("formal_commit")==m["formal_commit"] and audit["data/catalog.json"]["matches"],"catalog pin changed")
    m.update(base=base,submission_commit=new_sha,submission_branch=fork_branch,first_check_run=first["run_id"],first_artifact=bound,first_upstream_commit=oldbase,first_verdict_sha256=sha(receipt/"verdict.json"))
    runner=(template/"run.py").read_text().replace(oldstem,stem)
    runner=sub(runner,'detached(BASE, MANIFEST["base"])','''detached(BASE, MANIFEST["submission_commit"])
    parent = V.git(BASE, "rev-list", "--parents", "-n", "1", "HEAD").split()
    V.require(parent == [MANIFEST["submission_commit"], MANIFEST["base"]], "fork is not a direct one-parent child of the audited upstream base")
    paths = V.git(BASE, "diff-tree", "--no-commit-id", "--no-renames", "-r", "--name-status", MANIFEST["base"], "HEAD").splitlines()
    V.require(paths == ["A\\t" + PROOF["path"]], "fork commit must add exactly the intended proof")
    V.require(V.git(BASE, "ls-tree", "HEAD", "--", PROOF["path"]) == "100644 blob " + PROOF["git_blob"] + "\\t" + PROOF["path"], "unexpected tracked proof mode or blob")
    first = V.read_json(HERE / "first-result.json")
    previous = V.read_json(HERE / "first-verdict.json")
    V.require(V.sha256((HERE / "first-verdict.json").read_bytes()) == MANIFEST["first_verdict_sha256"] == first["verdict_sha256"], "first official verdict changed")
    prior = MANIFEST["first_artifact"]
    V.require(str(first["run_id"]) == str(MANIFEST["first_check_run"]) == prior["run_id"] and first["github_workflow_commit"] == prior["run_head"] and first["upstream_commit"] == MANIFEST["first_upstream_commit"], "wrong earlier official run, revision, or upstream input")
    V.require(V.sha256((HERE / "first-result.json").read_bytes()) == prior["raw_file_sha256"]["result.json"] and V.sha256((HERE / "first-verdict.json").read_bytes()) == prior["raw_file_sha256"]["verdict.json"], "first recorded files differ from the original artifact")
    V.require(first.get("official_checked") is True and first["candidate"] == PROOF and first["candidate_commit"] == MANIFEST["candidate_commit"], "first acceptance source mismatch")
    V.require(V.accepted_axioms(previous, EXPECTED, first["official_checker_exit_code"]) == first["axioms"], "first acceptance not genuine")''')
    runner=sub(runner,'not V.git(BASE, "ls-tree", "HEAD", "--", PROOF["path"])','not V.git(BASE, "ls-tree", MANIFEST["base"], "--", PROOF["path"])')
    runner=sub(runner,'"upstream_commit": MANIFEST["base"], "checkout": "detached HEAD",','''"upstream_commit": MANIFEST["base"], "checkout": "tracked proof on detached clean fork",
            "submission_repository": "tharunekam/open-math-agents", "submission_commit": MANIFEST["submission_commit"],
            "submission_branch": MANIFEST["submission_branch"], "first_check_run": MANIFEST["first_check_run"],''')
    runner=sub(runner,'        dest.parent.mkdir(exist_ok=True)\n        shutil.copyfile(CANDIDATE / SOURCE, dest)\n','')
    need(runner.count('["?? " + PROOF["path"]]')==3,"unexpected V1/V2 worktree checks")
    runner=runner.replace('["?? " + PROOF["path"]]','[]')
    workflow=(template/"workflow.yml").read_text().replace(oldstem,stem)
    workflow=sub(workflow,'name: W35 official forest H1 check','name: W35 final official check on tracked fork proof')
    workflow=sub(workflow,'repository: lefttosolve2/open-math-agents\n          ref: '+oldbase,'repository: tharunekam/open-math-agents\n          fetch-depth: 2\n          ref: '+new_sha)
    workflow=sub(workflow,'            /tools/\n            /data/','            /tools/\n            /data/\n            /'+target)
    workflow=workflow.replace('Check out the exact upstream main commit detached','Check out actual one-file fork commit and its parent')
    compile(runner,str(out/"run.py"),"exec")
    out.mkdir(parents=True);write(out/"manifest.json",m)
    cache["checker_commit"]=new_sha;write(out/"canonical-cache.json",cache)
    warm=(template/"warmup.py").read_text().replace(oldbase,new_sha).replace(sha(template/"canonical-cache.json"),sha(out/"canonical-cache.json"))
    compile(warm,str(out/"warmup.py"),"exec");(out/"warmup.py").write_text(warm)
    (out/"run.py").write_text(runner);(out/"workflow.yml").write_text(workflow)
    for name in ("canonical-cache.tar.gz","primary-source-license.json"):shutil.copyfile(template/name,out/name)
    for n in ("result","verdict"):shutil.copyfile(receipt/(n+".json"),out/("first-"+n+".json"))
    shutil.copyfile(base_audit,out/"confirmed-upstream-base.json")
    dest="research/math-fleet/workers/w35/"+stem+"/"
    files={p.resolve().as_posix():(".github/workflows/math-fleet-w35-"+stem+".yml" if p.name=="workflow.yml" else dest+p.name) for p in sorted(out.iterdir())}
    write(out/"push-map.json",files)
    return dict(first_check_run=first["run_id"],fork=new_sha,base=base,candidate_sha256=pf["sha256"],rendered=True,second_check_accepted=False)
if __name__=="__main__":
    pa=argparse.ArgumentParser(description=__doc__)
    for k in ("template","receipt","base-audit","out","engine"):pa.add_argument("--"+k,type=Path,required=True)
    for k in ("fork-commit","fork-branch","first-run","first-head","artifact-id","artifact-sha256"):pa.add_argument("--"+k,required=True)
    a=pa.parse_args();print(json.dumps(gen(a.template,a.receipt,a.base_audit,a.fork_commit,a.fork_branch,a.out,a.engine,a.first_run,a.first_head,a.artifact_id,a.artifact_sha256),indent=2))
