"""Run the new two-block descending proof and inspect every named axiom dependency."""
import base64,hashlib,json,os,pathlib,re,subprocess,sys,time,zipfile
sys.stdout.reconfigure(encoding="utf-8")
HERE=pathlib.Path(__file__).resolve().parent
out=pathlib.Path("descending-checked").resolve();out.mkdir(exist_ok=True)
if sys.argv[1]=="recover-owner-source":
    archive=pathlib.Path("original-fibre/fibre21-base.zip")
    assert hashlib.sha256(archive.read_bytes()).hexdigest()=="8ade34de1f250d30f19eca176109e38d00601dd7082f8670b59f38d3d5af7877"
    with zipfile.ZipFile(archive) as z:
        info=json.loads(z.read("manifest.json"))
        assert info["run"]=="47705347330"
        for name in ("OuterTail14.lean","OuterTail14.olean"):
            if name not in info["files"]:
                print("W382_ORIGINAL_FIBRE_ABSENT",name,flush=True);continue
            data=z.read(name);assert hashlib.sha256(data).hexdigest()==info["files"][name]
            print("W382_ORIGINAL_FIBRE_BOUND",name,len(data),info["files"][name],flush=True)
            if name.endswith(".lean"):
                (out/name).write_bytes(data)
                for i in range(0,len(data),2400):
                    print("W382_ORIGINAL_OUTER_SOURCE",i,base64.b64encode(data[i:i+2400]).decode(),flush=True)
    sys.exit(0)
scope=sys.argv[1]
lean=pathlib.Path(sys.argv[2]).resolve()
version=subprocess.check_output([str(lean),"--version"],text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
meta=json.loads((HERE/"counts.json").read_bytes())
names={"DescendingCore":["DirectionalAvailability.supports","LeftTwentyThree.choose_sound","LeftTwentyThree.rank_covers"],
       "Rank14":["enumeration","all_words"],"Rank13":["enumeration","all_words"],"Rank12":["enumeration","all_words"]}
raw=(HERE/(scope+".lean")).read_bytes()
if scope!="DescendingCore":
    header=b"module\nprelude\npublic import DescendingCore\npublic section\n"
    raw=raw.replace(b"\r\n",b"\n");assert raw.startswith(header)
    # The canonical submission checks every numerical computation in its defining module.
    # An ordinary public import in Lean 4.33 intentionally hides non-exposed definitions.
    core=(HERE/"DescendingCore.lean").read_bytes().replace(b"\r\n",b"\n")
    core=core.split(b"\n#print axioms OMA.Erdos142P23Suffix.",1)[0]
    raw=core+b"\n"+raw[len(header):]
(out/(scope+".lean")).write_bytes(raw)
if scope!="DescendingCore":assert json.loads((out/"DescendingCore.json").read_text())["accepted"]
arg=[str(lean),"-o",scope+".olean",scope+".lean"]
start=time.monotonic()
with (out/(scope+".log")).open("wb") as stream:
    try:
        code=subprocess.run(arg,cwd=out,env=dict(os.environ,LEAN_PATH=str(out)),stdout=stream,
            stderr=subprocess.STDOUT,timeout=1100 if scope in ("Rank12","Rank13") else 700).returncode
    except subprocess.TimeoutExpired:code=124
log=(out/(scope+".log")).read_bytes();lines=log.decode(errors="replace").splitlines()
for i,l in enumerate(lines):
    if ": error" in l or "excessive memory consumption" in l:
        print("DESCENDING_LEAN_ERROR",scope,"\n"+"\n".join(lines[i:i+17]),flush=True)
refs=re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                log.decode(errors="replace"),re.M);dependencies={}
for term in names[scope]:
    match=[x for x in refs if x[0].endswith("."+term)]
    if len(match)==1:dependencies[match[0][0]]=[v.strip() for v in match[0][1].split(",") if v.strip()]
allowed={"propext","Classical.choice","Quot.sound"}
record={"scope":scope,"canonical_source":meta["new_blob"],"harness_sha256":hashlib.sha256(raw).hexdigest(),
        "compiler":version,"command":arg,"exit":code,"seconds":round(time.monotonic()-start,3),
        "stdout_sha256":hashlib.sha256(log).hexdigest(),"axioms":dependencies}
record["accepted"]=code==0 and len(dependencies)==len(names[scope]) and all(set(v)<=allowed for v in dependencies.values())
(out/(scope+".json")).write_text(json.dumps(record,indent=2)+"\n")
print("DESCENDING_LEAN_VERDICT",json.dumps(record),flush=True)
sys.exit(0 if record["accepted"] else 1)
