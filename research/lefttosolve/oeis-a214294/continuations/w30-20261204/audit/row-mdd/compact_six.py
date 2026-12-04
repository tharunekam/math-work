"""Verify all upper five/six-hole masks from two canonical, level-local integer planes."""
from pathlib import Path
from types import SimpleNamespace
import gc,json,hashlib,sys,time,zlib
from plane_codec import planes,dec,unpack
from budget_witness import verify
from band_product import verify as band_verify
from shared_prefix import prefices
from row_mdd import Relation
from compact_cap import enumerate_words
from certify_caps import varint

def make(inp,out):
    n,l,r=unpack(inp)
    payload=planes(n,l,r,'plane')
    out.write_bytes(zlib.compress(payload,9))

def mkweighted(nodes,front):
    w=bytearray(b'WCF1')
    for i in (9,4,len(nodes)-2):w.extend(varint(i))
    for vals in nodes[2:]:
        w.append(sum(1<<i for i,c in enumerate(vals) if c))
        for c in vals:
            if c:w.extend(varint(c))
    for root in front:w.extend(varint(root))
    return bytes(w)

def readplane(p):
    data=zlib.decompress(p.read_bytes());assert data[:4]==b'PLN1'
    return dec(data,'plane')

def verify_all(wfile,lfile,out):
    start=time.monotonic()
    n,l,fr=readplane(wfile);assert len(fr)==85
    physical=verify(mkweighted(n,fr))
    geo=SimpleNamespace(h=9,nodes=n,level=l)
    F=[fr[i:i+5] for i in range(0,85,5)]
    d=Relation(1);d.frontier_ids={0}
    nodes,levels,actual=readplane(lfile)
    assert len(actual) in (5,7) and all(levels[r]==33 for r in actual)
    # Re-intern the independently supplied graph with equality of all four children.
    # This makes root ID comparison an exact structural equality check in one bank.
    remap=[0,1]
    for j,v in enumerate(nodes[2:],2):
        remap.append(d.mk(levels[j],tuple(remap[i] for i in v)))
    layout=[remap[i] for i in actual]
    pending,stats=prefices(geo,F,d,[4,5,6]);assert pending==layout[:3]
    # Every recomputed projection root equalled the interned supplied root.
    # All subsequent certificates can use the original small immutable table.
    del d, remap
    gc.collect()
    d=SimpleNamespace(nodes=nodes,level=levels)
    layout=actual
    r4,r5,r6=layout[:3];final5,final6=layout[-2:];checks=[]
    if len(layout)==7:
        m5,m6=layout[3:5]
        jobs=[(2,r4,0,0),(2,r4,m5,1),(2,r4,m6,2),(2,r5,m5,0),
              (2,r5,m6,1),(2,r6,m6,0),(5,m5,final5,0),
              (5,m5,final6,1),(5,m6,final6,0)]
    else:
        jobs=[(7,r4,0,0),(7,r4,final5,1),(7,r4,final6,2),(7,r5,final5,0),
              (7,r5,final6,1),(7,r6,final6,0)]
    for h,old,goal,budget in jobs:
        checks.append(band_verify(d,old,goal,h,budget))
        gc.collect()
    outputs=[]
    for root,k in ((final5,5),(final6,6)):
        def natural(x):
            return sum(((x>>(2*i))&1)<<i | ((x>>(2*i+1))&1)<<(33+i) for i in range(33))
        vals=sorted(natural(x) for x in enumerate_words(d,root))
        data=''.join(f'{n:017x}\n' for n in vals).encode()
        digest=hashlib.sha256(data).hexdigest()
        assert (len(vals),digest)==({5:(598,'a25c43caf144d567d027177ab2f3e614f39558ed8f27bac8fd5657cea4348283'),
                 6:(68770,'3f7578e071ca93483c2b2e00db78f81a0096de5662c430202324da9a5d01c8ee')}[k])
        outputs.append(dict(holes=k,upper_masks=len(vals),sha256=digest))
    r=dict(weighted=physical,upper=stats,checks=checks,outputs=outputs,total_seconds=time.monotonic()-start,
           raw_bytes=sum(len(zlib.decompress(x.read_bytes())) for x in (wfile,lfile)),
           compressed_bytes=wfile.stat().st_size+lfile.stat().st_size,
           compressed_digest=[hashlib.sha256(x.read_bytes()).hexdigest() for x in (wfile,lfile)])
    out.write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps({k:v for k,v in r.items() if k not in ('checks','upper','weighted')}),flush=True)
if __name__=='__main__':
    if sys.argv[1]=='make':make(*map(Path,sys.argv[2:]))
    else:verify_all(*map(Path,sys.argv[2:]))
