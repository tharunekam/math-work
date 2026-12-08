"""Compile disjoint physical rank-13 subtrees and require their kernel dependencies to match the stock policy."""
import hashlib,json,os,pathlib,re,subprocess,sys,time
sys.stdout.reconfigure(encoding="utf-8")
base=pathlib.Path(__file__).resolve().parent
out=pathlib.Path("rank13-receipts").resolve();out.mkdir(exist_ok=True)
kernel=pathlib.Path(os.environ["E142_NATIVE"]).resolve()
version=subprocess.check_output([str(kernel),"--version"],text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
spec=json.loads((base/"partition.json").read_bytes())
expected={z["prefix"]:z["theorem"] for z in spec["partition"]}
allowed={"propext","Classical.choice","Quot.sound"};ns="OMA.Erdos142P23Suffix.Erdos142Interval90.ClosedRank13."
def compile_module(name,checks,timeout):
    p=(base/(name+".lean"));source=subprocess.check_output(["git","cat-file","blob","HEAD:"+p.relative_to(pathlib.Path.cwd()).as_posix()])
    path=out/p.name;path.write_bytes(source)
    if name=="PackedRank13":source+=b"\n#print axioms OMA.Erdos142P23Suffix.Erdos142Interval90.ClosedRank13.WordTree.has_mem\n#print axioms OMA.Erdos142P23Suffix.Erdos142Interval90.ClosedRank13.join\n";path.write_bytes(source)
    cmd=[str(kernel),"-j1","-o",name+".olean",path.name];started=time.monotonic()
    with (out/(name+".log")).open("wb") as stream:
        try:status=subprocess.run(cmd,cwd=out,env=dict(os.environ,LEAN_PATH=str(out)),stdout=stream,stderr=subprocess.STDOUT,timeout=timeout).returncode
        except subprocess.TimeoutExpired:status=124
    output=(out/(name+".log")).read_bytes();s=output.decode(errors="replace");deps={}
    for decl in checks:
        m=re.findall("^'"+re.escape(decl)+r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",s,re.M)
        if len(m)==1:deps[decl]=[x.strip() for x in m[0].split(",") if x.strip()]
    ok=status==0 and set(deps)==set(checks) and all(set(x)<=allowed for x in deps.values())
    record={"name":name,"accepted":ok,"version":version,"command":cmd,"exit":status,"seconds":round(time.monotonic()-started,3),"input_sha256":hashlib.sha256(source).hexdigest(),"stdout_sha256":hashlib.sha256(output).hexdigest(),"axioms":deps}
    if ok:record["olean"]=hashlib.sha256((out/(name+".olean")).read_bytes()).hexdigest()
    else:print("RANK13_REAL_DIAGNOSTIC",name,"\n"+s[:8500],flush=True)
    (out/(name+".json")).write_text(json.dumps(record,indent=2)+"\n")
    print("RANK13_PREFIX_VERDICT",json.dumps(record),flush=True)
    return ok
def restore(kind):
    for src in pathlib.Path(kind).rglob("*.olean"):
        dst=out/src.name;raw=src.read_bytes()
        receipt=list(pathlib.Path(kind).rglob(src.stem+".json"))
        assert len(receipt)==1 and json.loads(receipt[0].read_bytes())["olean"]==hashlib.sha256(raw).hexdigest()
        assert not dst.exists() or dst.read_bytes()==raw
        dst.write_bytes(raw)
mode=sys.argv[1]
if mode=="base":
    assert compile_module("DescendingOpen",[],360)
    assert compile_module("PackedRank13",[ns+"WordTree.has_mem",ns+"join"],420)
elif mode=="group":
    restore("base-artifact");statuses=[]
    for tag in [int(t) for t in sys.argv[2].split(",")]:
        statuses.append(compile_module("Prefix"+str(tag),[ns+expected[tag]],1900))
    assert all(statuses)
elif mode=="join":
    restore("base-artifact");restore("prefix-artifacts")
    assert compile_module("AllRank13",[ns+"all_words"],360)
else:raise RuntimeError("unknown stage")
