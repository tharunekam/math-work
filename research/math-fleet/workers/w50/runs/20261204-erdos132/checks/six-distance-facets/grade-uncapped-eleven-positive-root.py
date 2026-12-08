"""Grade the unique nonempty sparse-six root without importing the other 110 unrelated endgames."""
import hashlib,json,os,re,shutil,subprocess,sys
from pathlib import Path
packet=Path(__file__).resolve().parent
work=Path(sys.argv[1]).resolve();work.mkdir(parents=True,exist_ok=True)
receipts=Path(sys.argv[2]).resolve();receipts.mkdir(parents=True,exist_ok=True)
env={**os.environ,"LEAN_PATH":str(work),"LEAN_NUM_THREADS":"1"}
get=lambda p: hash_p(p.read_bytes())
def hash_p(b): return hashlib.sha256(b).hexdigest()
revision=subprocess.check_output(["git","-C",str(packet),"rev-parse","HEAD"],text=True).strip()
version=subprocess.check_output(["lean","--version"],text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
for name in ["SixPinClique","UncappedElevenClique","UncappedElevenTraversal"]:
    shutil.copyfile(packet/(name+".lean"),work/(name+".lean"))
source=(packet/"SixPinCliqueData.lean").read_text()
bank=re.search(r"^def bank110 : Bank :=.*$",source,re.M)
assert bank
(work/"SixPinCliqueData.lean").write_text("import SixPinClique\nnamespace Erdos132.SixPinClique\n"+bank[0]+"\nend Erdos132.SixPinClique\n")
subprocess.run(["node",str(packet/"render-uncapped-eleven-traversal.js"),"110",str(work)],check=True)
order=[];seen=set()
def visit(name):
    if name in seen:return
    seen.add(name)
    for parent in re.findall(r"^import (\w+)$",(work/(name+".lean")).read_text(),re.M):
        if (work/(parent+".lean")).exists():visit(parent)
    order.append(name)
visit("UncappedTree110Closed")
assert "UncappedElevenTraversal" in order and "SixPinClique" in order
record={"revision":revision,"lean":version,"original_data_sha256":get(packet/"SixPinCliqueData.lean"),
    "render_sha256":get(packet/"render-uncapped-eleven-traversal.js"),"modules":{}}
for name in order:
    f=work/(name+".lean")
    cmd=["lean","-j1","-s","32768","-M","5200","-o",name+".olean",name+".lean"]
    raw=subprocess.run(cmd,cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    log=raw.stdout.decode(errors="replace")
    expected={line.split()[2] for line in f.read_text().splitlines() if line.startswith("#print axioms ")}
    ax={n:[x.strip() for x in v.split(",") if x.strip()] for n,v in re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log,re.M)}
    ok=raw.returncode==0 and "warning:" not in log and "sorryAx" not in log and expected<=set(ax) and all(set(v)<={"propext","Classical.choice","Quot.sound"} for v in ax.values())
    rec={"command":cmd,"exit":raw.returncode,"accepted":ok,"source_sha256":get(f),"stdout_sha256":hash_p(raw.stdout),"axioms":ax}
    (receipts/(name+".stdout")).write_bytes(raw.stdout)
    (receipts/f.name).write_bytes(f.read_bytes())
    if ok:
        obj=work/(name+".olean");rec["olean_sha256"]=get(obj)
        for path in work.glob(name+".olean*"):shutil.copyfile(path,receipts/path.name)
    record["modules"][name]=rec
    (receipts/"receipt.json").write_text(json.dumps(record,indent=2)+"\n")
    print(name,raw.returncode,log,flush=True)
    if not ok:sys.exit(1)
assert record["modules"]["UncappedTree110Closed"]["accepted"]
