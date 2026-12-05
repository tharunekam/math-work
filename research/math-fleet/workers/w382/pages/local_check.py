"""Track the consecutively checked first page of the original resolution graph."""
import hashlib,json,shutil,time
from pathlib import Path
p=Path(__file__).resolve().parents[1]
q=p/"probe/local-build"
modules=["ResolutionPages","ResolutionGeometry","ResolutionWindows",*json.loads((p/"pages/prefix-metadata.json").read_bytes())["modules"]]
stamp=str(time.time_ns());records=[]
for idx,name in enumerate(modules):
    source=(p/("lean" if idx<3 else "probe/prefix-generated")/(name+".lean"))
    h=hashlib.sha256(source.read_bytes()).hexdigest()
    for attempt in range(9):
        shutil.copyfile(source,q/source.name)
        ticket=q/"requests"/(f"47W382Page_{stamp}_{idx:02}_{attempt}.request")
        ticket.write_text(name+"\n")
        while not ticket.with_suffix(".exit").exists():time.sleep(2)
        r=json.loads(ticket.with_suffix(".receipt").read_bytes())
        assert r["source_sha256"]==h and r["module"]==name
        if r["exit"] in (-9,74):
            time.sleep(3);continue
        if r["exit"]!=0 or not r["olean_bytes"] or "sorryAx" in r["stdout"] or "warning:" in r["stdout"]:
            raise RuntimeError(name+" "+r["stdout"])
        records.append(r)
        (p/"checker/prefix-page-local.json").write_text(json.dumps({"complete":name=="CataloguePrefixPage","modules":records},indent=2)+"\n")
        print(name,r["olean_bytes"],flush=True);break
    else:raise RuntimeError(name+" exhausted local resources")
