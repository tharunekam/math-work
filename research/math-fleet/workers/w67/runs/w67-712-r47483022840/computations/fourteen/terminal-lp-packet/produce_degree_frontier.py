"""Generate reproducible, resumable compressed LP certificates and Lean sources."""
import argparse, gzip, hashlib, io, json, pathlib, tarfile, time
from generate_degree_links import generate
from emit_degree_links import emit
P = pathlib.Path

def git(b):
    return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()

def pack(obj):
    return (json.dumps(obj,separators=(",",":"))+"\n").encode()

def archive(files):
    out=io.BytesIO()
    with tarfile.open(fileobj=out,mode="w",format=tarfile.USTAR_FORMAT) as tar:
        for name,body in sorted(files.items()):
            info=tarfile.TarInfo(name)
            info.mode,info.size=0o644,len(body)
            tar.addfile(info,io.BytesIO(body))
    return gzip.compress(out.getvalue(),compresslevel=9,mtime=0)

def atomic(path,b):
    tmp=path.with_suffix(".tmp")
    tmp.write_bytes(b)
    tmp.replace(path)

def produce(frontier,out,pilot=None,indices=None):
    source=frontier.read_bytes()
    front=json.loads(source)
    if len(set(e["mask"] for e in front))!=len(front): raise ValueError("duplicate representative")
    indices=indices if indices is not None else sorted(range(len(front)),key=lambda i:(front[i].get("nodes") is None,front[i].get("nodes") or 0,i))
    if len(indices)!=len(set(indices)): raise ValueError("duplicate case index")
    old=json.loads(pilot.read_bytes()) if pilot else None
    out.mkdir(exist_ok=True,parents=True)
    origins={k+"_git_blob":git(P(__file__).with_name(f).read_bytes()) for k,f in [("generator","generate_degree_links.py"),("emitter","emit_degree_links.py")]}
    failed=[]
    for i in indices:
        if not 0<=i<len(front): raise ValueError("invalid case index")
        entry=front[i]
        name=f"FourteenCase{i:03d}"
        witness,receipt=out/(name+".tar.gz"),out/(name+".json")
        if receipt.exists() and witness.exists():
            r=json.loads(receipt.read_bytes())
            if r["archive_git_blob"]!=git(witness.read_bytes()) or r["base"]!=entry["mask"] or r["frontier_git_blob"]!=git(source) or any(r[k]!=v for k,v in origins.items()): raise ValueError("resume mismatch "+name)
            continue
        started=time.monotonic()
        try:
            c=old if old and old["base"]==entry["mask"] else generate(13,int(entry["mask"]),221)
            if (c["n"],c["old_count"],c["need"],c["base"],c["goal"])!=(13,174,47,entry["mask"],221): raise ValueError("shape mismatch")
            raw,lean=pack(c),emit(c,name).encode()
            leaves=[x["leaf"] for x in c["nodes"] if "leaf" in x]
            r=dict(schema="degree-lp-frontier-case-v1",index=i,base=entry["mask"],n=13,goal=221,old_edges=174,required_link_edges=47,native_nodes=entry.get("nodes"),nodes=len(c["nodes"]),leaves=len(leaves),max_leaf_terms=max(map(len,leaves)),max_weight=max(w for l in leaves for _,w in l),frontier_git_blob=git(source),raw_git_blob=git(raw),lean_git_blob=git(lean),raw_sha256=hashlib.sha256(raw).hexdigest(),lean_sha256=hashlib.sha256(lean).hexdigest(),kernel_status="not_recorded_by_generator",**origins)
            body=archive({"certificate.json":raw,f"FleetHelpers/{name}.lean":lean,"case.json":pack(r)})
            atomic(witness,body)
            r.update(archive_git_blob=git(body),archive_sha256=hashlib.sha256(body).hexdigest(),archive_bytes=len(body))
            atomic(receipt,pack(r))
            print("DONE",i,r["nodes"],len(body),round(time.monotonic()-started,2),flush=True)
        except Exception as e:
            atomic(out/(name+".failure.json"),pack(dict(index=i,base=entry["mask"],error=repr(e))))
            failed.append(i)
            print("FAILED",i,repr(e)[:200],flush=True)
    return failed

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("frontier",type=P)
    p.add_argument("output",type=P)
    p.add_argument("--pilot",type=P)
    p.add_argument("--index",type=int,action="append")
    a=p.parse_args()
    raise SystemExit(bool(produce(a.frontier,a.output,a.pilot,a.index)))
