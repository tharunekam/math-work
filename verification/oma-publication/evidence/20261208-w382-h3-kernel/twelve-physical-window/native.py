"""Rebuild each twelve-site capacity, then obtain the native kernel's bridge and physical rank verdict."""
import hashlib, json, os, pathlib, re, subprocess, sys, time
sys.stdout.reconfigure(encoding="utf-8")
root=pathlib.Path("twelve-window-results").resolve(); root.mkdir(exist_ok=True)
lean=pathlib.Path(os.environ["E142_NATIVE"]).resolve()
version=subprocess.check_output([str(lean),"--version"],text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
raw=subprocess.check_output(["git","cat-file","blob","HEAD:verification/oma-publication/evidence/20261208-w382-h3-kernel/twelve-physical-window/TwelveWindows.lean"])
source=raw.decode("utf-8")
table=int(re.search(r"def capacityBits : Nat := 0x([a-f0-9]+)",source)[1],16)
values=[]
for w in range(4096):
    legal=not any(w & (w>>d) & (w>>(2*d)) & (w>>(3*d)) for d in range(1,4))
    capacity=max([w.bit_count() if legal else 0]+[values[w^(1<<j)] for j in range(12) if w&(1<<j)])
    assert capacity==((table>>(4*w))&15)
    values.append(capacity)
assert len(values)==4096 and values[-1]==8
names=["OMA.Erdos142P23Suffix.Erdos142Interval90.TwelveWindow.capacity_mono","OMA.Erdos142P23Suffix.Erdos142Interval90.TwelveWindow.window_upper","OMA.Erdos142P23Suffix.Erdos142Interval90.TwelveWindow.twoWindows_upper","OMA.Erdos142P23Suffix.Erdos142Interval90.WindowSelector.choose_sound","OMA.Erdos142P23Suffix.Erdos142Interval90.WindowSelector.rank_covers","OMA.Erdos142P23Suffix.Erdos142Interval90.WindowRank14.enumeration","OMA.Erdos142P23Suffix.Erdos142Interval90.WindowRank14.all_words"]
raw=(source+"\n"+"\n".join("#print axioms "+n for n in names[:-2])+"\n").encode("utf-8")
def check(name,raw,names,limit):
    path=root/(name+".lean");path.write_bytes(raw)
    cmd=[str(lean),"-j1","-M4096","-o",name+".olean",path.name];start=time.monotonic()
    with (root/(name+".log")).open("wb") as output:
        try:code=subprocess.run(cmd,cwd=root,stdout=output,stderr=subprocess.STDOUT,timeout=limit).returncode
        except subprocess.TimeoutExpired:code=124
    stdout=(root/(name+".log")).read_bytes();lines=stdout.decode(errors="replace").splitlines()
    found={}
    for n in names:
        pat=r"^'"+re.escape(n)+r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
        matching=re.findall(pat,stdout.decode(errors="replace"),re.M)
        if len(matching)==1:found[n]=[x.strip() for x in matching[0].split(",") if x.strip()]
    passed=code==0 and set(found)==set(names) and all(set(a)<={"propext","Quot.sound","Classical.choice"} for a in found.values())
    result={"target":name,"version":version,"command":cmd,"exit":code,"kernel_seconds":round(time.monotonic()-start,3),"source_sha256":hashlib.sha256(raw).hexdigest(),"stdout_sha256":hashlib.sha256(stdout).hexdigest(),"axioms":found,"passed":passed}
    if passed: result["object_sha256"]=hashlib.sha256((root/(name+".olean")).read_bytes()).hexdigest()
    for i,l in enumerate(lines):
        if ": error" in l:print("TWELVE_WINDOW_DIAGNOSTIC",name,"\n"+"\n".join(lines[i:i+15]),flush=True)
    (root/(name+".json")).write_text(json.dumps(result,indent=2)+"\n")
    print("TWELVE_WINDOW_KERNEL",json.dumps(result),flush=True)
    return passed

assert check("TwelveWindows",raw,names,3000)
