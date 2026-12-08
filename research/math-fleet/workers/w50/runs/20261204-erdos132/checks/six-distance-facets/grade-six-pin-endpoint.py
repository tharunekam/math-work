"""Run three standard-library-only proof files on the hash-pinned compiler."""
import hashlib, json, os, re, shutil, subprocess, sys
from pathlib import Path

packet = Path(__file__).resolve().parent
receipt = Path(sys.argv[1]).resolve()
receipt.mkdir(parents=True, exist_ok=True)
os.environ["LEAN_PATH"] = str(receipt)
def run(cmd):
    p=subprocess.run(cmd,cwd=receipt,capture_output=True,encoding="utf8",errors="replace")
    return p.returncode, p.stdout+p.stderr
ret,version=run(["lean","--version"])
if ret or "4.33.1" not in version:
    raise RuntimeError(version)
fail=False
report={"head":os.environ.get("GITHUB_SHA"),"version":version.strip(),"runs":[]}
for name in ("SixPinClique","ElevenDiameterTransversal","SixPinCliqueData"):
    path=receipt/(name+".lean")
    shutil.copyfile(packet/path.name,path)
    cmd=["lean","-j","1","-o",name+".olean",name+".lean"]
    code,output=run(cmd)
    (receipt/(name+".log")).write_text(output,encoding="utf8")
    bad=bool(re.search(r"(?m)(?:^|:\d+:\d+: )(?:warning|error):|sorryAx|Lean\.ofReduceBool",output))
    axiom_lists=re.findall(r"depends on axioms:\s*\[([^\]]*)\]",output)
    if any(atom.strip() not in {"propext","Classical.choice","Quot.sound"} for group in axiom_lists for atom in group.split(",") if atom.strip()):
        bad=True
    source=path.read_bytes()
    git=hashlib.sha1(b"blob "+str(len(source)).encode()+b"\0"+source).hexdigest()
    report["runs"].append({"module":name,"source_blob":git,"command":cmd,"exit":code,"checked":code==0 and not bad})
    fail=fail or code!=0 or bad
    print(name,code,output,flush=True)
(receipt/"receipt.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf8")
sys.exit(int(fail))
