"""Run the original stock checker on one exact Green step in a native Apple Silicon worktree."""
import hashlib
import json
import os
import pathlib
import platform
import re
import resource
import shutil
import signal
import subprocess
import sys
import time

def check(ok, why):
    if not ok:
        raise ValueError(why)

def output(args, cwd):
    return subprocess.check_output(args,cwd=cwd,text=True).strip()

def git(repo,*args):
    return output(["git",*args],repo)

def sha(buf):
    return hashlib.sha256(buf).hexdigest()

def write(path, value):
    path.write_text(json.dumps(value,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")

def source_blob(path):
    data=path.read_bytes()
    return hashlib.sha1(f"blob {len(data)}\0".encode()+data).hexdigest()

def source_check(src, git_blob, digest=None):
    check(source_blob(src)==git_blob,"Git blob mismatch: "+str(src))
    if digest is not None:
        check(sha(src.read_bytes())==digest,"SHA-256 mismatch: "+str(src))

def main():
    mode, manifest, worker, canonical, formal, record=sys.argv[1:]
    m=json.loads(pathlib.Path(manifest).read_bytes())
    worker, canonical, formal, record=map(lambda x:pathlib.Path(x).resolve(),(worker,canonical,formal,record))
    record.mkdir(parents=True,exist_ok=True)
    check(platform.system()=="Darwin" and platform.machine().lower() in ("arm64","aarch64"),"Expected native Apple Silicon")
    check(git(canonical,"rev-parse","HEAD")==m["fork"] and git(canonical,"show","-s","--format=%P","HEAD")==m["base"],"Clean fork or base changed")
    edit=git(canonical,"diff","--no-renames","--name-status",m["base"],m["fork"])
    check(edit=="A\t"+m["parent_path"],"Clean one-reduction fork differs")
    source_check(canonical/m["parent_path"],m["parent_blob"])
    source_check(canonical/m["prior_path"],m["prior_blob"])
    source_check(canonical/"tools/check.sh",m["checker"])
    source_check(canonical/"tools/lint.py",m["lint"])
    source_check(canonical/"data/catalog.json",m["catalog"])
    check(json.loads((canonical/"data/catalog.json").read_bytes())["meta"]["upstreamCommit"]==m["formal"],"Original catalogue and Formal Conjectures pin")
    candidate=worker/m["source_worker_path"]
    source_check(candidate,m["source_blob"],m["source_sha256"])
    check(candidate.stat().st_size==m["source_bytes"]<=524288,"Source length")
    local=canonical/m["proof_path"]
    check(git(canonical,"ls-tree","HEAD","--",m["proof_path"])=="","Earlier exact proof in pinned checkout")
    if mode=="prepare":
        local.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(candidate,local)
        source_check(local,m["source_blob"],m["source_sha256"])
        cmd=[sys.executable,"-I","tools/lint.py",m["proof_path"],"data/catalog.json"]
        h=subprocess.run(cmd,cwd=canonical,capture_output=True)
        (record/"lint.stdout").write_bytes(h.stdout)
        (record/"lint.stderr").write_bytes(h.stderr)
        print(h.stdout.decode(),flush=True)
        check(h.returncode==0,"Unmodified stock lint")
        v=json.loads(h.stdout)
        check(v["ok"] and v["errors"]==[] and v["file"]==m["proof_path"] and v["prerequisite"]==m["parent_path"] and v["theorem"]=="OMA.solution" and v["target"]==m["target_type"],"Exact registered proof lint")
        write(record/"input.json",m)
        return
    check(mode=="stock","Choose prepare or stock")
    source_check(local,m["source_blob"],m["source_sha256"])
    check(git(formal,"rev-parse","HEAD")==m["formal"] and git(formal/".lake/packages/mathlib","rev-parse","HEAD")==m["mathlib"],"Pinned Formal/Mathlib checkouts")
    version=output(["lean","--version"],formal)
    check(output(["lean","--githash"],formal)==m["lean"] and "version 4.33.1," in version and re.search(r"(?:aarch64|arm64)-apple-(?:darwin|macos)",version,re.I),"Expected original compiler")
    env=dict(os.environ,OMA_FC=str(formal))
    cmd=["bash",str(canonical/"tools/check.sh"),m["proof_path"],str(record/"verdict.json")]
    start=time.monotonic()
    with (record/"checker.stdout").open("wb") as out,(record/"checker.stderr").open("wb") as err:
        proc=subprocess.Popen(cmd,cwd=canonical,env=env,stdout=out,stderr=err,start_new_session=True)
        try:
            rc=proc.wait(timeout=6800)
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid,signal.SIGKILL)
            proc.wait()
            rc=124
    res={"command":cmd,"cwd":str(canonical),"exit_status":rc,"wall_seconds":time.monotonic()-start,
          "platform":platform.platform(),"machine":platform.machine(),"compiler":version,
          "formal":git(formal,"rev-parse","HEAD"),"mathlib":git(formal/".lake/packages/mathlib","rev-parse","HEAD"),
          "source_git":source_blob(local),"checker_git":source_blob(canonical/"tools/check.sh"),
          "actual_rusage_children_maxrss_bytes":resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
          "platform_hard_memory_limit_bytes":None,"original_build_limit_seconds":1200,
          "original_lean_limit_seconds":1800,"outer_limit_seconds":6800}
    write(record/"resources.json",res)
    for name in ("checker.stdout","checker.stderr","verdict.json","resources.json"):
        if (record/name).exists():
            print("ORIGINAL "+name,flush=True)
            print((record/name).read_text(encoding="utf-8",errors="replace"),flush=True)
    check(res["source_git"]==m["source_blob"] and res["checker_git"]==m["checker"] and res["formal"]==m["formal"] and res["mathlib"]==m["mathlib"],"Inputs moved during original check")
    check(rc==0,"Original stock rejection or infrastructure fault; see original verdict above")
    verdict=json.loads((record/"verdict.json").read_bytes())
    check(verdict["ok"] and verdict["errors"]==[] and verdict["verdict"]=="accepted" and verdict["type"]=="step","Original positive stock result required")
    for k,v in {"file":m["proof_path"],"prerequisite":m["parent_path"],"theorem":"OMA.solution","target":m["target_type"]}.items():
        check(verdict[k]==v,"Wrong registered "+k)
    raw=verdict["log"].strip()
    check(len(raw)<6000 and re.search(r"^OMA_AUDIT_[0-9a-f]{32}$",raw,re.M) and not re.search(r":\d+:\d+: (warning|error):",raw),"Original complete warning-free audit")
    matches=re.findall(r"^'OMA\.solution' depends on axioms:\s*\[([^\]]*)\]\s*$",raw,re.M)
    empty=re.findall(r"^\x27OMA\.solution\x27 does not depend on any axioms\s*$",raw,re.M)
    check(len(matches)+len(empty)==1,"Missing original proof axiom audit")
    axs=[x.strip() for x in matches[0].split(",") if x.strip()] if matches else []
    check(set(axs)<={"propext","Classical.choice","Quot.sound"},"Unapproved axiom")
    write(record/"verified.json",{"verdict_sha256":sha((record/"verdict.json").read_bytes()),"source_sha256":m["source_sha256"],"axioms":axs,"resources":res})

if __name__=="__main__":
    main()
