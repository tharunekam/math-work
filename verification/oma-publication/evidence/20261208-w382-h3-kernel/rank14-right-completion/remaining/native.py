"""Replay the proof on the signer's operating system and check the exact two remaining disjoint statements."""
import os,pathlib,subprocess,hashlib,json,re,time
root=pathlib.Path("mac-kernel").resolve();root.mkdir(exist_ok=True)
version=subprocess.check_output([os.environ["E142_NATIVE"],"--version"],text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
prior=pathlib.Path("owner/research/math-fleet/workers/w382/finset-package/portable-h3/rank-fourteen/RankFourteenRight.lean").read_bytes()
assert hashlib.sha256(prior).hexdigest()=="65dc7eefdb9b1e6b529d68fca4f82403aaa67e458362f887e5bfcb47783c37fe"
remain=pathlib.Path("harness/verification/oma-publication/evidence/20261208-w382-h3-kernel/rank14-right-completion/remaining/EndRankRemainder.lean").read_bytes()
axioms={"propext","Classical.choice","Quot.sound"}
for name,raw,goals in [("RankFourteenRight",prior,["OMA.Erdos142P23Suffix.FourTermInterval.opposite23_at_either_fourteen"]),("EndRankRemainder",remain,["OMA.Erdos142P23Suffix.FourTermInterval."+n for n in ["end_block_sum","endRank_bounds","opposite23_at_max_fourteen","opposite23_iff_two_remaining"]])]:
    (root/(name+".lean")).write_bytes(raw)
    cmd=[os.environ["E142_NATIVE"],"-j1","-M4096","-o",name+".olean",name+".lean"];start=time.monotonic()
    proc=subprocess.run(cmd,cwd=root,env=dict(os.environ,LEAN_PATH=str(root)),stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=1800)
    (root/(name+".log")).write_bytes(proc.stdout);out=proc.stdout.decode(errors="replace")
    if proc.returncode:print("ENDRANK_ERROR",name,out[-12500:],flush=True)
    dependencies={}
    for goal in goals:
        match=re.findall("^'"+re.escape(goal)+r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",out,re.M)
        if len(match)==1: dependencies[goal]=[a.strip() for a in match[0].split(",") if a.strip()]
    accepted=not proc.returncode and set(dependencies)==set(goals) and all(set(v)<=axioms for v in dependencies.values())
    result={"name":name,"native":version,"command":cmd,"exit":proc.returncode,"seconds":round(time.monotonic()-start,3),"source_sha256":hashlib.sha256(raw).hexdigest(),"axioms":dependencies,"accepted":accepted,"stdout_sha256":hashlib.sha256(proc.stdout).hexdigest()}
    if accepted:result["object_sha256"]=hashlib.sha256((root/(name+".olean")).read_bytes()).hexdigest()
    (root/(name+".json")).write_text(json.dumps(result,indent=2)+"\n")
    print("ENDRANK_NATIVE",json.dumps(result),flush=True)
    assert accepted
