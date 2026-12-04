"""Compose signed two-row languages and bounded-cost physical strip images."""
from functools import lru_cache
from pathlib import Path
from row_mdd import Relation
from band_product import groups
from compact_cap import enumerate_words
from verify_row_mdd import Input
from certify_caps import packet,varint
import sys,hashlib,json,time,zlib,gc

def load_prefix(path,md):
    raw=zlib.decompress(path.read_bytes());assert raw[:4]==b'CAP1';f=Input(raw[4:]);n=f.nat()
    rd=Input(f.b[f.i:f.i+n]);f.i+=n;count=rd.nat();ids=[0,1]
    for _ in range(count):
        mask=rd.byte();assert 0<mask<16
        ch=tuple(ids[rd.nat()] if mask>>i&1 else 0 for i in range(4))
        levs={md.level[c] for c in ch if c};assert len(levs)==1
        ids.append(md.mk(levs.pop()+1,ch))
    rd.end();roots=[ids[f.nat()] for _ in range(f.nat())];f.end()
    assert all(md.level[n]==33 for n in roots)
    return roots

def projector(md,h,B):
    span=h+2;word=(1<<span)-1;lower=(1<<h)-1;pool=groups(h)
    @lru_cache(None)
    def moves(state,pre,last):
        u=state&word;v=state>>span;out=set()
        for a,b,c in pool[:1] if last else pool:
            if a&u or b&v or (a|u)&pre:continue
            f=a|u|pre
            charge=h-(f&lower).bit_count()
            if charge<=B:out.add(((v|b)|(c<<span),f>>h,charge))
        return tuple(sorted(out))
    @lru_cache(None)
    def project(src,state,rem):
        if not src:return 0
        if src==1:return int(state==0 and rem==0)
        lev=md.level[src];ks=[set() for _ in range(4)]
        for digit,child in enumerate(md.nodes[src]):
            if not child:continue
            for s,label,delta in moves(state,digit,lev<=2):
                if delta<=rem:
                    ans=project(child,s,rem-delta)
                    if ans:ks[label].add(ans)
        def join(nodes):
            n=0
            for k in sorted(nodes):n=md.union(n,k)
            return n
        return md.mk(lev,tuple(map(join,ks)))
    return project,moves

def main():
    inp,physical,output=map(Path,sys.argv[1:]);t=time.monotonic();d=Relation(1);d.frontier_ids={0}
    roots=load_prefix(inp,d);d.frontier_ids.update(roots)
    checked=[];layers=[roots]
    lowest=4
    for h,lo in ((2,4),(5,5)):
        f,edges=projector(d,h,6-lowest);fresh=[]
        for total in range(lo,7):
            preds=[f(r,0,total-(lowest+i)) for i,r in enumerate(roots) if lowest+i<=total]
            v=0
            for a in preds:v=d.union(v,a)
            fresh.append(v);d.frontier_ids.add(v)
            print('band',h,'total',total,'size',d.count(v),'project',f.cache_info().currsize,flush=True)
        checked.append(dict(height=h,output_counts=[d.count(i) for i in fresh],
                  memo=f.cache_info().currsize,physicalmoves=edges.cache_info().currsize))
        f.cache_clear();edges.cache_clear();gc.collect()
        if lo==4:
            assert fresh[0]==0;fresh=fresh[1:]
        lowest=5
        roots=fresh;layers.append(roots)
    j=json.loads(zlib.decompress(physical.read_bytes()))
    expected=set().union(*(set(j[k]['physical']) for k in ('23','24','33')))
    expected.update(x for p in j['two_spine'] for x in p['masks'])
    def natural(x):
        return sum(((x>>(2*i))&1)<<i | ((x>>(2*i+1))&1)<<(33+i) for i in range(33))
    got={f'{natural(x):017x}' for x in enumerate_words(d,roots[1])}
    assert got==expected and d.count(roots[0])==598
    ns,_=packet(d)
    remap={n:i for i,n in enumerate([0,1]+d.retained())}
    raw=b'CAP2'+varint(len(ns))+ns+b''.join(varint(len(layer))+b''.join(varint(remap[n]) for n in layer) for layer in layers)
    enc=zlib.compress(raw,9)
    path=output.parent/'complete-six-languages.cap.zlib';path.write_bytes(enc)
    rec=dict(input_members=[d.count(x) for x in layers[0]],layers=checked,full6=len(got),
             full6_sha256=hashlib.sha256(('\n'.join(sorted(got))+'\n').encode()).hexdigest(),
             language_nodes=len(d.retained()),raw_bytes=len(raw),compressed_bytes=len(enc),
             sha256=hashlib.sha256(enc).hexdigest(),wall_seconds=time.monotonic()-t)
    output.write_text(json.dumps(rec,indent=2)+'\n');print(json.dumps(rec),flush=True)
if __name__=='__main__':main()
