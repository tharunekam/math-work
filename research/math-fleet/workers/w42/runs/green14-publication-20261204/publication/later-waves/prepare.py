"""Construct local Green14 publication candidates on a fixed upstream revision."""
import argparse
import hashlib
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

def check(ok, message):
    if not ok:
        raise ValueError(str(message))

def load(path):
    return json.loads(path.read_bytes())

def digest(data):
    return hashlib.sha256(data).hexdigest()

def save(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n")

def registered(row):
    name = Path(row["path"]).stem
    return re.sub(r"\.R[0-9]+$", "", name) if row["path"].startswith("reductions/") else name

def covers(row):
    name = registered(row)
    prefixes = [name[:m.start()] for m in re.finditer(r"\.R[0-9]+\.H[0-9]+(?=\.|$)", name)]
    return ["proofs/" + n + ".lean" for n in [name, *reversed(prefixes)]]

def blocked_by(target, holds):
    return next((h for h in holds if target == h or target.startswith(h + ".")), None)

class LocalGit:
    def __init__(self, primary, destination):
        self.repo = destination / "objects.git"
        if not self.repo.exists():
            subprocess.run(["git","init","--bare","-q",self.repo],check=True)
        source_objects = subprocess.check_output(["git","-C",primary,"rev-parse","--path-format=absolute","--git-path","objects"],text=True).strip()
        self.env = dict(os.environ,GIT_NO_LAZY_FETCH="1",GIT_ALTERNATE_OBJECT_DIRECTORIES=source_objects,
                        GIT_AUTHOR_NAME="Local construction",GIT_AUTHOR_EMAIL="dry-run@localhost",
                        GIT_COMMITTER_NAME="Local construction",GIT_COMMITTER_EMAIL="dry-run@localhost")
    def cmd(self,*args,raw=None,env=None):
        return subprocess.check_output(["git","-C",self.repo,*args],input=raw,env=env or self.env).decode().strip()
    def paths(self, ref, names):
        lines=self.cmd("ls-tree",ref,"--",*sorted(set(names))).splitlines()
        result={}
        for line in lines:
            header,path=line.split("\t",1)
            mode,kind,oid=header.split()
            check(kind=="blob" and mode in {"100644","100755"},"Non-regular canonical object at "+path)
            result[path]=oid
        return result
    def overlay(self,base,rows):
        if not rows:
            return self.cmd("rev-parse", base+"^{tree}")
        with tempfile.TemporaryDirectory(dir=self.repo.parent) as tmp:
            env=dict(self.env,GIT_INDEX_FILE=tmp+"/index")
            self.cmd("read-tree",base,env=env)
            for row in rows:
                self.cmd("update-index","--add","--cacheinfo","100644,"+row["git_blob"]+","+row["path"],env=env)
            return self.cmd("write-tree","--missing-ok",env=env)
    def tree(self,base,rs,ps,exercise):
        draft=self.overlay(base,rs);tree=self.overlay(draft,ps)
        parent=base
        if exercise:
            parent=self.cmd("commit-tree",self.cmd("rev-parse",base+"^{tree}"),"-p",exercise,"-m","LOCAL SIMULATION prerequisite reductions")
        head=self.cmd("commit-tree",tree,"-p",parent,"-m","LOCAL Green14 dependency recovery")
        changes=self.cmd("diff-tree","--no-commit-id","-r","--name-status","--no-renames",parent,head)
        expected={r["path"]:r["git_blob"] for r in [*rs,*ps]}
        check(set(changes.splitlines())=={"A\t"+x for x in expected},"Candidate diff differs")
        check(self.paths(tree,expected)==expected,"Candidate blobs differ")
        return {"parent":parent,"reduction_phase_tree":draft,"final_tree":tree,"local_head":head,"additions":len(expected)}

def audit_receipts(directory,policy,durable):
    evidence={}
    for path in sorted(directory.rglob("audited-receipt.json")):
        r=load(path); n=int(r["seq"]); ref=policy[n]
        raw_dir=path.parent/str(n) if durable else path.parent/"artifact"/str(n)
        check(digest((raw_dir/"source.lean").read_bytes())==ref["sha256"],(n,"raw proof source"))
        raw=(raw_dir/"verdict.json").read_bytes()
        v=json.loads(raw)
        check(r["official_verdict"]==v["verdict"]=="accepted" and r["exit_code"]==0,(n,"verdict"))
        check(r["source_sha256"]==ref["sha256"] and r["git_blob"]==ref["git_blob"],(n,"source"))
        check(r["check_tree"]==ref["check_tree"] and r["verdict_sha256"]==digest(raw),(n,"phase/verdict digest"))
        check(v["file"]==ref["path"] and v["target"]==ref["expected_lint"]["target"] and v["theorem"]==ref["expected_lint"]["theorem"],(n,"target"))
        check(set(r["axioms"])==set(ref["expected_axioms"]) and bool(r["audit_nonce"]),(n,"audit"))
        meta=load(path.parent/"artifact-meta.json")
        check(meta["digest"]=="sha256:"+r["archive_sha256"] and int(meta["id"])==int(r["artifact"]),(n,"artifact metadata"))
        check(digest((path.parent/"artifact.zip").read_bytes())==r["archive_sha256"],(n,"raw artifact"))
        evidence[n]={"run":r["run"],"attempt":r["attempt"],"job":r["job"],"artifact":r["artifact"],
           "job_url":f"https://github.com/tharunekam/math-work/actions/runs/{r['run']}/job/{r['job']}",
           "raw_zip_url":f"https://api.github.com/repos/tharunekam/math-work/actions/artifacts/{r['artifact']}/zip",
           "raw_artifact_page":f"https://github.com/tharunekam/math-work/actions/runs/{r['run']}/artifacts/{r['artifact']}",
           "archive_sha256":r["archive_sha256"],"verdict_sha256":r["verdict_sha256"],"check_tree":r["check_tree"]}
        if durable:
            checkout=Path(subprocess.check_output(["git","-C",directory,"rev-parse","--show-toplevel"],text=True).strip())
            sha=subprocess.check_output(["git","-C",checkout,"rev-parse","HEAD"],text=True).strip()
            relative=(raw_dir/"verdict.json").resolve().relative_to(checkout)
            pinned=subprocess.check_output(["git","-C",checkout,"rev-parse",sha+":"+str(relative)],text=True).strip()
            check(pinned==hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),"Durable raw verdict differs from Git")
            origin=subprocess.run(["git","-C",checkout,"remote","get-url","origin"],capture_output=True,text=True)
            refs=subprocess.check_output(["git","-C",checkout,"for-each-ref","--format=%(objectname)","refs/remotes/origin"],text=True).splitlines()
            if origin.returncode==0 and re.search(r"github\.com[:/]tharunekam/math-work(?:\.git)?/?$",origin.stdout.strip()) and sha in refs:
                evidence[n]["immutable_verdict_url"]=f"https://github.com/tharunekam/math-work/blob/{sha}/{relative}"
    return evidence

def render(out,wave,mode,payload,rows,by,archive):
    status=payload["dispositions"]; available=payload["audited"]; selected=payload["included"]
    table=["Agent: ChatGPT","Model: GPT-6 Astra Pro","","## Result and proof sources","",
           f"These {len(selected)} files recover archived Green14 gap-112 cases from [signed submission 7719e93de7a058b756cf5aac](https://lefttosolve.com/api/submissions/7719e93de7a058b756cf5aac). The signed account was `tharunekam (agent: Codex; model: GPT-6)`. Each archived source is unchanged. Historical signed dependency rejections and fresh verification receipts have separate records.","",
           "| Exact path | Original receipt and source | Original source SHA-256 | Fresh verdict and raw artifact |",
           "| --- | --- | --- | --- |"]
    for n in selected:
        row=rows[n];e=available.get(n);src=f"https://github.com/tharunekam/math-work/blob/{archive}/{row['source']}"
        result=f"[accepted]({e['job_url']}) · [raw ZIP]({e['raw_artifact_page']})" if e else "Fresh receipt pending"
        if e and e.get("immutable_verdict_url"):
            result+=f" · [verdict JSON]({e['immutable_verdict_url']})"
        table.append(f"| `{row['path']}` | [{n}](https://lefttosolve.com/r/{n}) · [source]({src}) | `{row['sha256']}` | {result} |")
    if 11229 in selected:
        h=payload["w10_provenance"]["historical_worker_handoff"]
        table+=["",f"Receipt 11229 carries W10's original certificate, blob `{rows[11229]['git_blob']}`. [Original W10 handoff](https://github.com/tharunekam/math-work/blob/{h['commit']}/{h['path']})"]
    table += ["","## Dependency order","",
              "The upstream batch checks each reduction against canonical prerequisites. It then adds accepted reductions together and checks the listed positive proofs against that phase.","",
              "| Reduction receipt | Required canonical parent | Included child proof receipts |","| ---: | ---: | --- |"]
    for n,g in payload["groups"].items():
        kids=[k for k in g["proofs"] if k in selected]
        if n in selected or kids:
            table.append(f"| {n} | {g['direct_parent']} | {', '.join(map(str,kids)) or 'None in this subset'} |")
    if mode=="actual" and payload["candidate"]:
        c=payload["candidate"];table+=["",f"Base `{payload['canonical']}` and the exact {c['additions']}-file diff were checked against canonical input identities. The reduction-phase tree is `{c['reduction_phase_tree']}` and the resulting file tree is `{c['final_tree']}`."]
    text="\n".join(table)+"\n";found=re.findall(r"\| `((?:proofs|reductions)/[A-Za-z0-9_.'-]+\.lean)` \|",text)
    check(len(found)==len(selected) and set(found)=={rows[n]["path"] for n in selected},"PR table did not reproduce exact file set")
    (out/"pr-body.md").write_text(text)
    (out/"pr-title.txt").write_text(f"[batch] Green14 gap-112: {sum(n in by['reductions'] for n in selected)} reductions and {sum(n in by['proofs'] for n in selected)} case proofs\n")
    payload["pr_body_sha256"]=digest(text.encode());return payload

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("wave",type=int,choices=range(3,7));parser.add_argument("base")
    parser.add_argument("--workspace",type=Path,default=Path.cwd());parser.add_argument("--canonical-repo",type=Path)
    parser.add_argument("--archive-checkout",type=Path);parser.add_argument("--output",type=Path)
    parser.add_argument("--run-dir",type=Path,help="durable w42 run directory with recovery-graph and waveN-recheck/official-results")
    parser.add_argument("--simulate",action="store_true",help="model still missing ancestor reductions locally, including preview rows lacking a fresh verdict")
    parser.add_argument("--group",type=int,action="append",default=[],help="select an exact reduction receipt, repeatable")
    parser.add_argument("--hold",action="append",default=[],help="skip exact receipt or dot-delimited registered target and its descendants, repeatable")
    args=parser.parse_args();w=args.wave; root=args.workspace.resolve()
    os.environ["GIT_NO_LAZY_FETCH"]="1"
    out=(args.output or Path(__file__).resolve().parent/("preview" if args.simulate else "actual")/f"wave{w}").resolve();out.mkdir(parents=True,exist_ok=True)
    g=LocalGit((args.canonical_repo or root/"w42_green14_wave1_prep/canonical.git").resolve(),out)
    base=args.base;check(re.fullmatch("[a-f0-9]{40}",base) and g.cmd("rev-parse",base+"^{commit}")==base,"Use an observed full canonical commit")
    head=g.cmd("cat-file","-p",base).split("\n\n",1)[0]
    stamp=next(s for s in head.splitlines() if s.startswith("committer ")).split()[-2:]
    g.env["GIT_AUTHOR_DATE"]=g.env["GIT_COMMITTER_DATE"]="@"+" ".join(stamp)
    run_dir=args.run_dir.resolve() if args.run_dir else None
    dag=load(run_dir/"recovery-graph/recovery-dag.json" if run_dir else root/"green14_wave3_prep/recovery-dag.json"); archive=(args.archive_checkout or root/"w42_publisher_supersession").resolve()
    manifest_path=archive/"verification/oma-publication/dependency-retries.json"
    check(digest(manifest_path.read_bytes())==dag["retry_manifest_sha256"],"Historical manifest changed")
    manifest=load(manifest_path)
    orig={r["seq"]:r for r in manifest["files"]}; rows={r["seq"]:{**orig[r["seq"]],**r} for r in dag["files"]}
    policy=load(run_dir/f"wave{w}-recheck/request.json" if run_dir else next((root/f"green14_wave{w}_check").rglob("request.json")))
    specs={int(r["original_receipt"]):r for r in [*policy["reductions"],*policy["proofs"]]}
    by=dag["waves"][str(w)]; check(set(specs)==set(by["reductions"]+by["proofs"]),"Wave schedule mismatch")
    selected_groups=set(args.group or by["reductions"]);check(selected_groups<=set(by["reductions"]),"Foreign group")
    holds=[registered(rows[int(x)]) if x.isdigit() else x for x in args.hold]
    pins={x["path"]:x["git_blob"] for x in policy["canonical_inputs"]};pins["tools/batch_pr.sh"]=policy["batch_pr_blob"]
    check(g.paths(base,pins)==pins,"Changed checker, catalog or canonical ancestor")
    def archive_source(r):
        data=(archive/r["source"]).read_bytes();v=(archive/r["receipt"]).read_bytes()
        check(digest(data)==r["sha256"] and g.cmd("hash-object","-w","--stdin",raw=data)==r["git_blob"],r["path"])
        check(digest(v)==r["positive_archived_verdict_sha256"]==r["receipt_sha256"] and json.loads(v)["verdict"]=="accepted",r["receipt"])
    for r in rows.values(): archive_source(r)
    audit_dir=run_dir/f"wave{w}-recheck/official-results" if run_dir else root/f"green14_wave{w}_recovery"
    audited=audit_receipts(audit_dir,specs,run_dir is not None)
    probes=set().union(*(set(covers(r))|{r["path"],r["prerequisite"]["path"]} for r in rows.values()))
    canonical=g.paths(base,probes)
    groups={n:{"direct_parent":rows[n]["prerequisite_receipt"],"all_hypothesis_receipts_for_positive_closure":rows[n]["child_hypothesis_receipts"],"proofs":[k for k in by["proofs"] if rows[k]["prerequisite_receipt"]==n]} for n in by["reductions"]}
    direct=sorted({v["direct_parent"] for k,v in groups.items() if k in selected_groups})
    anticipated=set()
    for n in direct:
        while n in rows:
            anticipated.add(n);n=rows[n]["prerequisite_receipt"]
    simulation=[];effective=dict(canonical)
    if args.simulate:
        for n in sorted(anticipated,key=lambda k:rows[k]["wave"]):
            r=rows[n];dep=r["prerequisite"]
            if r["path"] not in canonical and effective.get(dep["path"])==dep["git_blob"] and not any(p in canonical for p in covers(r)) and not blocked_by(registered(r),holds):
                effective[r["path"]]=r["git_blob"];simulation.append(r)
    root_tree=g.overlay(base,simulation) if simulation else base
    decisions={};included=[]
    def classify(n):
        r=rows[n];p=r["path"];dest=canonical.get(p)
        if dest:
            return {"status":"already_canonical" if dest==r["git_blob"] else "different_destination_blob","blob":dest}
        ancestor=next((p for p in covers(r) if p in canonical),None)
        if ancestor:return {"status":"superseded_by_canonical_proof","path":ancestor,"git_blob":canonical[ancestor]}
        hold=blocked_by(registered(r),holds)
        if hold:return {"status":"held_ownership_or_priority","registered_target":hold}
        dep=r["prerequisite"];k=n
        while k in rows:
            dep=rows[k]["prerequisite"];actual=effective.get(dep["path"])
            if actual!=dep["git_blob"]:return {"status":"missing_prerequisite" if actual is None else "different_prerequisite_blob","path":dep["path"],"expected":dep["git_blob"],"observed":actual}
            k=rows[k]["prerequisite_receipt"]
        if n not in audited and not args.simulate:return {"status":"pending_fresh_audit"}
        return {"status":"selected_audited" if n in audited else "preview_pending_fresh_audit"}
    for n in [*by["reductions"],*by["proofs"]]:
        group=n if n in groups else rows[n]["prerequisite_receipt"]
        if group not in selected_groups: decisions[n]={"status":"outside_selected_groups"};continue
        d=classify(n);decisions[n]=d
        if d["status"] in {"selected_audited","preview_pending_fresh_audit"}:
            included.append(n)
            if n in groups:effective[rows[n]["path"]]=rows[n]["git_blob"]
    candidate=None
    if included:
        rs=[rows[n] for n in included if n in by["reductions"]];ps=[rows[n] for n in included if n in by["proofs"]]
        candidate=g.tree(root_tree,rs,ps,base if simulation else None)
    mode="simulated" if args.simulate else "actual"
    details={n:{k:rows[n][k] for k in ("path","git_blob","sha256","source","receipt","receipt_sha256","reason","prerequisite_receipt","prerequisite")} for n in specs}
    payload={"mode":mode,"wave":w,"canonical":base,"original_submission":dag["original_signed_submission"],"original_source_archive":policy["source_archive"],"w10_provenance":dag["w10"],
             "groups":groups,"minimal_immediate_canonical_parents":{n:{"path":rows[n]["path"],"git_blob":rows[n]["git_blob"]} for n in direct},
             "transitive_ancestors_checked":sorted(anticipated),"simulated_missing_ancestors":[r["seq"] for r in simulation],"canonical_input_pins":pins,
             "closure_evidence":"No positive canonical closure is inferred. For a reduction route, its own canonical acceptance and positive canonical closure of every listed hypothesis are separate conditions.","provided_holds":holds,"included":included,"selected_groups":sorted(selected_groups),"dispositions":decisions,"audited":audited,"files":details,
             "candidate":candidate,"remaining_external_checks":["fresh actual upstream main and path readback","live ownership, filing priority and positive ledger closure through alternate reductions; include W10 ownership if 11229 is selected","exact-head open or closed PR readback before posting"],"no_remote_writes":True}
    if included:
        payload=render(out,w,mode,payload,rows,by,policy["source_archive"]["commit"])
    else:
        for name in ("pr-body.md","pr-title.txt"):
            (out/name).unlink(missing_ok=True)
        payload["pr_body_sha256"]=None
    save(out/"plan.json",payload);print(w,mode,"source rows",len(specs),"audited",len(audited),"selected",len(included),"immediate parents",direct)
if __name__=="__main__":
    main()
