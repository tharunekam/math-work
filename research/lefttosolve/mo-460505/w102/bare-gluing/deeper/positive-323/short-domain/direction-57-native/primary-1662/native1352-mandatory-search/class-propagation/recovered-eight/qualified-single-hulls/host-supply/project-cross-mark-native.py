"""Select unfixed native models and project the complete proved long-axis and native obstructions."""
import argparse,base64,collections,hashlib,json,struct,sys,zlib
from pathlib import Path
from importlib.machinery import SourceFileLoader
N=2187
def sha(x):return hashlib.sha256(x).hexdigest()
def decode(v):return zlib.decompress(base64.b64decode(v))
def encode(v):return base64.b64encode(zlib.compress(v,9)).decode()
def bit(b,i):return b[i//8]>>(i%8)&1
def marked(b,i):b[i//8]|=1<<(i%8)
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("geometry",type=Path);p.add_argument("rows",type=Path);p.add_argument("output",type=Path)
    p.add_argument("--marks",type=int,nargs="*",default=[])
    p.add_argument("--native-certificates",type=Path)
    p.add_argument("--partial",action="store_true")
    a=p.parse_args();a.output.mkdir(exist_ok=True,parents=True);hs=a.geometry/"host-supply"
    geo=SourceFileLoader("field",str(a.geometry/"project-boundary.py")).load_module()
    prior=json.loads((hs/"native-physical/all-34.json").read_bytes());mask=bytearray(decode(prior["bitmask_zlib_base64"]))
    bank=bytearray(decode(prior["native_zlib_base64"]))
    assert sha(mask)=="88cd77d42fa5a48d400867629fc9781ce8e092683c6f79ebb713523e934f0e74" and sha(bank)==prior["native_sha256"]
    frozen={tuple(map(int,l.split())) for l in (a.geometry/"known.tsv").read_text().splitlines()}
    orig=a.rows.read_bytes();assert sha(orig)=="1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5"
    records=list(struct.iter_unpack("<BH26H",orig));files=sorted((hs/"global-long").glob("mark-*.verified.json"))
    assert a.partial or len(files)==34
    keys=[];domains={}
    for f in files:
        j=json.loads(f.read_bytes());assert j["input_signed"]==prior["bitmask_sha256"]
        keys.extend(j["signed_keys"])
    assert len(set(keys))==len(keys)
    for k in keys:
        d,t=divmod(k,N)
        for axis in (d,geo.rep[geo.add(d,t)],geo.rep[geo.add(d,geo.neg[t])]):
            i=axis*N+t;assert not bit(mask,i);marked(mask,i)
    held=0;removed={};support=collections.defaultdict(lambda:collections.defaultdict(set));conclusive={}
    if a.native_certificates:
        nc=json.loads(a.native_certificates.read_bytes())
        conclusive={int(k):v for k,v in nc["verified_obstructions"].items()}
    selected=set(a.marks);assert not selected.intersection({7,19})
    for m,j,*ds in records:
        if not bit(bank,8192*m+j):continue
        cells=list(zip(ds[::2],ds[1::2])); families=geo.signed_families(cells)
        causes=[k for k in families if bit(mask,k)]
        ix=8192*m+j
        if causes or ix in conclusive:
            removed[ix]=causes or ["native-physical"]
            bank[ix//8]&=~(1<<(ix%8))
        elif m in selected:
            sig=sorted(geo.signed_families([v for v in cells if v not in frozen]))
            assert sig and all(k not in keys for k in sig)
            domains[ix]=sig
        for k in families:support[k][m].add(ix)
        if m==19 and not causes and ix not in conclusive:held+=1
    orig_supports={int(m):set(v["support"]) for m,v in json.loads((a.geometry/"all-native-meeting-lines.json").read_bytes())["native_marks"].items()}
    more={}
    for k,marks in support.items():
        if bit(mask,k) or not k%N:continue
        d,t=divmod(k,N);axes={d,geo.rep[t],geo.rep[geo.add(d,t)],geo.rep[geo.add(d,geo.neg[t])]}
        for m,idxs in marks.items():
            # A compulsory nonshort in the two projective lines forces the
            # same unique vector host. Exhaust its complete signed alternatives.
            if axes & orig_supports[m] and all(i in removed for i in idxs):
                more[k]=[m,sorted(i%8192 for i in idxs)]
                for q in axes-{geo.rep[t]}:marked(mask,q*N+t)
                break
    kept=sum(b.bit_count() for b in bank);assert 16951-kept==len(removed)
    for ix,sig in domains.items():assert all(not bit(mask,k) for k in sig)
    out=dict(prior=prior["bitmask_sha256"],complete_next_marks=[int(f.name[5:7]) for f in files],
        physical_signed_keys=sorted(keys),native_remaining=kept,held_mark19=held,removed_ids=removed,
        additional_native_exclusive_long=more,updated_cells=sum(b.bit_count() for b in mask),
        bitmask_sha256=sha(mask),bitmask_zlib_base64=encode(mask),native_sha256=sha(bank),native_zlib_base64=encode(bank))
    (a.output/"projected.json").write_text(json.dumps(out,separators=(",",":"))+"\n")
    (a.output/"mask.bin").write_bytes(mask)
    (a.output/"native-signatures.txt").write_text("".join(f"{i} {len(sig)} "+" ".join(map(str,sig))+"\n" for i,sig in sorted(domains.items())))
    print(len(files),len(keys),len(removed),len(more),out["updated_cells"],kept,len(domains),held)
if __name__=="__main__":main()
