"""Produce exact LP refutations/classification for particular 12→13 parents."""
import argparse, collections, gzip, hashlib, io, itertools, json, os, pathlib, tarfile, time
from generate_degree_links import generate
from emit_degree_links import emit

P=pathlib.Path
PARENTS="a130e4c2d3ad8a460bc8e7f9000e299c83ea7cb4"
MAPS="a48f788d91208af3190b8e71f352fe7391bb2781"
CHILDREN="4e677573ae2c98f083d3791280ca7a915accee6a"

def git(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def serial(obj): return (json.dumps(obj,separators=(",",":"))+"\n").encode()
def bit(s): return int(s[::-1],2)
def read(path,sha):
    raw=path.read_bytes()
    if git(raw)!=sha: raise ValueError("dependency blob mismatch: "+str(path))
    return raw

def inputs(parent_file,map_file,child_file):
    ordered=json.loads(gzip.decompress(read(parent_file,PARENTS)))
    parents=[]
    for count,size in [(134,4881),(135,89),(136,4)]:
        entries=ordered["s12e"+str(count)]
        if len(entries)!=size: raise ValueError("parent cohort cardinality")
        for s in entries:
            if len(s)!=220 or s.count("1")!=count: raise ValueError("old hypergraph signature")
            parents.append(bit(s))
    if len(set(parents))!=4974: raise ValueError("duplicate old mask")
    children=[int(x["mask"]) for x in json.loads(read(child_file,CHILDREN))]
    pairs=list(itertools.combinations(range(12),2))
    triples=list(itertools.combinations(range(12),3))
    target={t:i for i,t in enumerate(itertools.combinations(range(13),3))}
    maps=collections.defaultdict(dict)
    for line in read(map_file,MAPS).decode().splitlines():
        idx,bits,child,perm=line.split()
        i,c=int(idx),int(child)
        p=[int(x,16) for x in perm]
        link=bit(bits)
        if sorted(p)!=list(range(13)) or len(bits)!=66 or link in maps[i] or link.bit_count()+parents[i].bit_count()!=174: raise ValueError("wrong orbit map")
        edges=[t for j,t in enumerate(triples) if parents[i]>>j&1]
        edges.extend(e+(12,) for j,e in enumerate(pairs) if link>>j&1)
        relabelled=sum(1<<target[tuple(sorted(p[v] for v in t))] for t in edges)
        if relabelled!=children[c]: raise ValueError("incorrect link isomorphism")
        maps[i][link]=[c,p]
    if sum(map(len,maps.values()))!=1036 or {v[0] for rows in maps.values() for v in rows.values()}!=set(range(138)):
        raise ValueError("incomplete positive trace")
    return parents,maps

def archive(files):
    out=io.BytesIO()
    with tarfile.open(fileobj=out,mode="w",format=tarfile.USTAR_FORMAT) as tar:
        for name,data in sorted(files.items()):
            ti=tarfile.TarInfo(name);ti.size=len(data);ti.mode=0o644
            tar.addfile(ti,io.BytesIO(data))
    return gzip.compress(out.getvalue(),compresslevel=9,mtime=0)

def write(path,body):
    tmp=path.with_suffix(".tmp");tmp.write_bytes(body);tmp.replace(path)

def run(parents,maps,indices,goal,folder,limit):
    folder.mkdir(parents=True,exist_ok=True)
    bad=[]
    for i in indices:
        base=parents[i]
        if goal==175 and base.bit_count()<135: raise ValueError("not an eligible 175 parent")
        keys=sorted(maps.get(i,{})) if goal==174 else []
        name=f"ThirteenE{goal}P{i:04d}"
        pack=folder/(name+".tar.gz")
        summary=folder/(name+".json")
        if pack.exists() and summary.exists():
            exists=json.loads(summary.read_bytes())
            if exists["archive_git_blob"]!=git(pack.read_bytes()) or int(exists["base"])!=base or exists["goal"]!=goal: raise ValueError("resume mismatch")
            continue
        start=time.monotonic()
        try:
            c=generate(12,base,goal,keys,limit,lambda n:print("ACTIVE",goal,i,n,round(time.monotonic()-start,2),flush=True),pair_cap=102)
            name_source=emit(c,name).encode()
            raw=serial(c)
            record=dict(schema="exact-12-13-pair-degree-case-v1",index=i,base=str(base),goal=goal,old_edges=base.bit_count(),need=goal-base.bit_count(),
                parent_source=PARENTS,positive_trace=MAPS,child_source=CHILDREN,smaller_order=11,smaller_cap=102,
                generator_git_blob=git(P(__file__).with_name("generate_degree_links.py").read_bytes()),
                lean_git_blob=git(name_source),raw_git_blob=git(raw),
                nodes=len(c["nodes"]),leaves=sum("leaf" in x for x in c["nodes"]),listed=len(keys),
                kernel_status="pending")
            positives=[[str(link),*maps[i][link]] for link in keys]
            body=archive({"certificate.json":raw,"FleetHelpers/"+name+".lean":name_source,"maps.json":serial(positives),"case.json":serial(record)})
            write(pack,body);record.update(archive_git_blob=git(body),archive_bytes=len(body))
            write(summary,serial(record))
            print("DONE",goal,i,record["listed"],record["nodes"],len(body),round(time.monotonic()-start,2),flush=True)
        except Exception as e:
            write(folder/(name+".failure.json"),serial({"index":i,"goal":goal,"error":repr(e)}))
            print("FAILED",goal,i,repr(e)[:220],flush=True);bad.append(i)
    return bad

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("inputs",type=P);p.add_argument("output",type=P);p.add_argument("goal",type=int,choices=[174,175])
    p.add_argument("indices",nargs="*",type=int);p.add_argument("--start",type=int);p.add_argument("--stop",type=int,default=4974);p.add_argument("--node-limit",type=int,default=60000)
    a=p.parse_args();parents,maps=inputs(a.inputs/"parents.gz",a.inputs/"trace.txt",a.inputs/"children.json")
    indices=a.indices or list(range(a.start if a.start is not None else (0 if a.goal==174 else 4881),a.stop))
    if len(indices)!=len(set(indices)) or any(i<0 or i>=len(parents) for i in indices): raise ValueError("invalid parent indices")
    print("VALIDATED",len(parents),sum(map(len,maps.values())),flush=True)
    raise SystemExit(bool(run(parents,maps,indices,a.goal,a.output,a.node_limit)))
