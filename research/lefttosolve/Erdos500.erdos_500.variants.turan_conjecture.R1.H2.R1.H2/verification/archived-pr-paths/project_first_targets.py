"""Read only the digest-bound W251 gzip members; compare every verified version.

Supply the original GitHub artifact ZIP as a local path, or pass '-' and send
its HTTPS download URL on stdin. A successful range read authenticates the row
member bytes against the separate Linux replay job 145942982276. It does not
claim to hash the whole range-read ZIP or refresh live PR status.
"""
import collections, gzip, hashlib, io, json, re, sys, urllib.request, zipfile
from pathlib import Path

SIZE=204232518
ZIP_SHA="092652ac1ecad754f386f27499cee7c6e1720b39a32c54b9e9ab2d749bd28898"
PIN={
    "current-paths.jsonl.gz":"08f686c4256891d5431e70dd91cafea2ef7a58deb877ebc077cabf52134973d3",
    "current-roster.jsonl.gz":"4cb39a30aeef4b29cfcd30211a0b601dbefa12c68e146722c37516d79cdd14b8",
    "unresolved.jsonl.gz":"34e5f6328475f4ad99ea1c13761a8ce544600306957334bfc3bc2b449e75d573"}
LEAF="Erdos500.erdos_500.variants.turan_conjecture.R1.H2.R1.H2"
ROOTS=("wp-hodge-conjecture","wpc-yang-mills-existence-and-mass-gap")
EXACT={"proofs/"+i+".lean":i for i in (LEAF,*ROOTS)}
REDUCTION=re.compile(r"reductions/("+"|".join(map(re.escape,ROOTS))+r")\.R[0-9]+\.lean")
OID=re.compile(r"[a-f0-9]{40}\Z")
def require(ok,msg):
    if not ok: raise ValueError(msg)
class Part(io.RawIOBase):
    def __init__(self,url): self.url=url; self.pos=0; self.transferred=0
    def seekable(self): return True
    def tell(self): return self.pos
    def seek(self,offset,whence=0):
        p=(0,self.pos,SIZE)[whence]+offset
        if p<0: raise OSError("negative seek")
        self.pos=p;return p
    def read(self,amount=-1):
        n=max(0,SIZE-self.pos) if amount<0 else min(max(0,SIZE-self.pos),amount)
        if not n:return b""
        require(n<=32<<20,"unexpected large range")
        lo=self.pos; hi=lo+n-1
        req=urllib.request.Request(self.url,headers={"Range":f"bytes={lo}-{hi}","Accept-Encoding":"identity"})
        with urllib.request.urlopen(req,timeout=45) as response:
            require(response.status==206 and response.headers.get("Content-Range")==f"bytes {lo}-{hi}/{SIZE}","invalid range identity")
            b=response.read(n+1)
        require(len(b)==n,"unexpected range length")
        self.pos+=n;self.transferred+=n
        return b
def matched(p):
    if p in EXACT: return EXACT[p],"exact proof"
    m=REDUCTION.fullmatch(p)
    return (m.group(1),"immediate reduction") if m else None
def key(d,roster=False):
    k=(d["number" if roster else "pr"],d["baseRefOid" if roster else "base"],d["headRefOid" if roster else "head"])
    require(type(k[0]) is int and k[0]>0 and OID.fullmatch(k[1]) and OID.fullmatch(k[2]),"invalid version")
    return k
def main(arg):
    if arg=="-":
        url=sys.stdin.readline().strip()
        require(url.startswith("https://"),"HTTPS download URL required")
        handle=Part(url); mode="three independently digest-bound members via HTTP Range"
    else:
        handle=Path(arg).open("rb"); mode="all ZIP bytes and three members"
        require(handle.seek(0,2)==SIZE,"wrong ZIP size");handle.seek(0)
        require(hashlib.file_digest(handle,"sha256").hexdigest()==ZIP_SHA,"wrong ZIP digest");handle.seek(0)
    with handle:
        with zipfile.ZipFile(handle) as z:
            names=collections.Counter(z.namelist())
            rows={}
            for fn,digest in PIN.items():
                require(names[fn]==1,"invalid member multiplicity")
                info=z.getinfo(fn);require(0 < info.file_size <= 32<<20 and 0 < info.compress_size <= 32<<20,"unexpected member size")
                data=z.read(fn)
                require(hashlib.sha256(data).hexdigest()==digest,"wrong digest for "+fn)
                rows[fn]=[json.loads(l) for l in gzip.decompress(data).splitlines()]
        transport=getattr(handle,"transferred",None)
    roster={key(r,True):r for r in rows["current-roster.jsonl.gz"]}
    require(len(roster)==len(rows["current-roster.jsonl.gz"])==45457 and len({k[0] for k in roster})==45457,"invalid frozen roster")
    verified=set(); hits=[]; counts=collections.Counter()
    for d in rows["current-paths.jsonl.gz"]:
        k=key(d); require(k in roster and k not in verified,"unbound or duplicate verified version")
        ps=d["paths"];require(type(ps) is list and all(type(p) is str and p and "\x00" not in p for p in ps) and len(set(ps))==len(ps),"invalid path vector")
        verified.add(k);r=roster[k];require(r["state"]=="OPEN","wrong state at historical observation")
        counts[r["baseRefName"]]+=1
        matches=[(m[0],m[1],p) for p in sorted(ps) if (m:=matched(p))]
        if matches:hits.append({"pr":k[0],"base":k[1],"head":k[2],"state_at_observation":r["state"],"base_ref":r["baseRefName"],"observed_updated":r["updatedAt"],"title":r["title"],"matches":matches})
    unresolved={key(r) for r in rows["unresolved.jsonl.gz"]}
    require(len(verified)==12022 and len(unresolved)==len(rows["unresolved.jsonl.gz"])==33435 and not unresolved & verified and verified|unresolved==roster.keys(),"inconsistent partition")
    result={"artifact":15968810616,"source_native_run":47583802151,"independent_replay_job":145942982276,"member_sha256":PIN,"zip_sha256_from_independent_replay":ZIP_SHA,"read_mode":mode,"range_bytes":transport,"frozen":len(roster),"covered":len(verified),"unresolved":len(unresolved),"base_refs":counts,"hits":hits,"observed_utc":["2026-12-05T19:17:17Z","2026-12-05T19:24:31Z"],"scope":"Frozen observed versions; no statement about later or unexamined versions."}
    print(json.dumps(result,ensure_ascii=True,sort_keys=True))
if __name__=="__main__": main(sys.argv[1])
