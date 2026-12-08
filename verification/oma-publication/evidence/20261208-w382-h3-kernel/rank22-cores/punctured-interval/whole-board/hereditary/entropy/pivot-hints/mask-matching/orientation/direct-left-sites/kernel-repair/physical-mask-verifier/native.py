"""Kernel-check the genuine rank-14 right bound after independently auditing all its numerical premises."""
import hashlib,json,os,pathlib,re,subprocess,sys,time
sys.stdout.reconfigure(encoding="utf-8")
root=pathlib.Path("right14-verified").resolve();root.mkdir(exist_ok=True)
lean=pathlib.Path(os.environ["E142_NATIVE"]).resolve()
version=subprocess.check_output([str(lean),"--version"],text=True).strip();assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
source=subprocess.check_output(["git","cat-file","blob","HEAD:verification/oma-publication/evidence/20261208-w382-h3-kernel/rank22-cores/punctured-interval/whole-board/hereditary/entropy/pivot-hints/mask-matching/orientation/direct-left-sites/kernel-repair/physical-mask-verifier/RankFourteenRight.lean"])
cases=json.loads(subprocess.check_output(["git","cat-file","blob","HEAD:verification/oma-publication/evidence/20261208-w382-h3-kernel/rank14-right-completion/cases.json"]))
assert len(cases["oriented_words"])==31 and len(cases["input_cores"])==17
assert sorted(w for c in cases["input_cores"] for w in c["extends_to"])==cases["oriented_words"]
for c in cases["input_cores"]:
    assert c["witness"].encode() in source
    assert all(w&c["core_word"]==c["core_word"] for w in c["extends_to"])
text=source.decode()
directive="set_option maxRecDepth 131072 in\nset_option maxHeartbeats 0 in\nprivate def suffix14Core"
assert directive in text
prefix=text.split(directive,1)[0]
# Cut only the physical input definitions.  The general right helper is exactly the one in the canonical candidate.
helper_names=["OMA.Erdos142.Omission."+s for s in ["listedMask_bit","eraseMask_listed","packedMask_eq","childrenMask_eq","verifyMask_eq","maskAccepted_eq","maskAccepted_sound"]]
prefix=prefix[prefix.index("namespace OMA.Erdos142.Omission"):]
helper="module\nprelude\npublic import Lean\npublic section\n"+prefix+"\nend OMA.Erdos142.Omission\n"+"\n".join("#print axioms "+n for n in helper_names)+"\n"
results={}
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
        if ": error" in l:print("MASKVERIFY_DIAGNOSTIC",name,"\n"+"\n".join(lines[i:i+15]),flush=True)
    (root/(name+".json")).write_text(json.dumps(result,indent=2)+"\n")
    print("MASKVERIFY_KERNEL",json.dumps(result),flush=True)
    return passed
assert check("RightGeneral",helper.encode(),helper_names,300)
assert check("RankFourteenRight",source,["OMA.Erdos142.Omission.verifyMask_eq","OMA.Erdos142.Omission.maskAccepted_sound","OMA.Erdos142.Omission.suffix14Catalogue",cases["checked_theorem"]],3900)
