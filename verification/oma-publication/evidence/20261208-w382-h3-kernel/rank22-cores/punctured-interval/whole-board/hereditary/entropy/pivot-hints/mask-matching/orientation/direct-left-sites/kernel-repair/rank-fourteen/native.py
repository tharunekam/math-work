"""Run actual Lean on the common left proof, the full right-mask lemma and the rank-fourteen inventory."""
import hashlib,json,os,pathlib,re,shutil,subprocess,sys,time
root=pathlib.Path(__file__).resolve().parent
out=pathlib.Path("native-left").resolve()
out.mkdir(exist_ok=True)
lean=pathlib.Path(sys.argv[1]).resolve()
version=subprocess.check_output([str(lean),"--version"],text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
env=dict(os.environ,LEAN_PATH=str(out))
meta=json.loads((root/"rank-fourteen.json").read_text())
allowed={"propext","Classical.choice","Quot.sound"}
names={"PhysicalBase":["forbidden_clear"],"RootAvailability":["maskCandidates_keeps","example_right_sites"],
       "LeftCoverage":["ForwardCap44.all","forbidden_clear","family_contains","rank_covers"],
       "RankFourteen":["enumeration","all_physical_fourteen"]}
def check(part,limit):
    src=(root/(part+".lean")).read_bytes()
    (out/(part+".lean")).write_bytes(src)
    command=[str(lean),"-o",part+".olean",part+".lean"]
    start=time.monotonic()
    stream=out/(part+".log")
    with stream.open("wb") as h:
        try: code=subprocess.run(command,cwd=out,env=env,stdout=h,stderr=subprocess.STDOUT,timeout=limit).returncode
        except subprocess.TimeoutExpired: code=124
    raw=stream.read_bytes();lines=raw.decode(errors="replace").splitlines()
    for i,line in enumerate(lines):
        if ": error" in line:print("LEFT_COMPILER_DIAGNOSTIC",part,"\n"+"\n".join(lines[i:i+15]),flush=True)
    axes={}
    reports=re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",raw.decode(errors="replace"),re.M)
    for needle in names[part]:
        found=[(n,v) for n,v in reports if n.endswith("."+needle)]
        if len(found)==1:
            axes[found[0][0]]=[v.strip() for v in found[0][1].split(",") if v.strip()]
    record={"component":part,"canonical_blob":meta["canonical_blob"],"source_sha256":hashlib.sha256(src).hexdigest(),
            "stdout_sha256":hashlib.sha256(raw).hexdigest(),"exit":code,"lean":version,"command":command,
            "seconds":round(time.monotonic()-start,3),"axes":axes}
    record["accepted"]=code==0 and len(axes)==len(names[part]) and all(set(x)<=allowed for x in axes.values())
    (out/(part+".json")).write_text(json.dumps(record,indent=2)+"\n")
    print("LEFT_NATIVE_RESULT",json.dumps(record),flush=True)
    return record["accepted"]
if sys.argv[2]=="support":
    ok=check("PhysicalBase",120)
    if ok:ok=check("RootAvailability",180)
elif sys.argv[2]=="coverage":ok=check("LeftCoverage",840)
elif sys.argv[2]=="rank":
    assert json.loads((out/"LeftCoverage.json").read_text())["accepted"]
    ok=check("RankFourteen",1100)
else:raise ValueError("unknown proof stage")
sys.exit(0 if ok else 1)
