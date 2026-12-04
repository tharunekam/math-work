"""Check all five-hole upper interfaces from two typed finite DAGs and physical tiles."""
from functools import lru_cache
from pathlib import Path
from types import SimpleNamespace
import hashlib,json,sys,time,zlib
from certify_caps import packet,varint
from verify_row_mdd import Input
from row_mdd import Relation
from budget_witness import read,verify
from budget_patterns import pre,seam
from band_product import load_language,verify as band_verify

def construct(paths,out):
    d=Relation(1);d.frontier_ids={0}
    roots=[load_language(d,p) for p in paths];d.frontier_ids.update(roots)
    ns,_=packet(d);ids={n:i for i,n in enumerate([0,1]+d.retained())}
    data=b'IFC1'+varint(len(ns))+ns+b''.join(varint(ids[n]) for n in roots)
    out.write_bytes(zlib.compress(data,9))

def parse(path):
    raw=zlib.decompress(path.read_bytes());assert raw[:4]==b'IFC1'
    rd=Input(raw[4:]);n=rd.nat();assert n<=len(rd.b)-rd.i
    st=Input(rd.b[rd.i:rd.i+n]);rd.i+=n
    count=st.nat();nodes=[None,None];levels=[0,0];seen=set()
    for i in range(count):
        m=st.byte();assert 0<m<16
        row=tuple(st.nat() if m>>j&1 else 0 for j in range(4))
        assert all(c<len(nodes) and (c>0)==bool(m>>j&1) for j,c in enumerate(row))
        below={levels[c] for c in row if c};assert len(below)==1
        h=below.pop()+1;assert h<=33 and (h,row) not in seen
        seen.add((h,row));nodes.append(row);levels.append(h)
    st.end();roots=[rd.nat() for _ in range(4)];rd.end()
    assert all(1<n<len(nodes) and levels[n]==33 for n in roots)
    return SimpleNamespace(nodes=nodes,level=levels),roots

def enumerate_words(graph,root):
    if root==0:return
    if root==1:
        yield 0;return
    for d,c in enumerate(graph.nodes[root]):
        for word in enumerate_words(graph,c):yield 4*word+d

def first_stage(h,front,d,outD,roots):
    @lru_cache(None)
    def halves(j,spent,u,v):
        if j==0:return (0,) if spent==u==v==0 else ()
        choices=set()
        for old in range(spent+1):
            s=front[j-1][old]
            if not s:continue
            for up,vp,_,label in pre(d,s,(u,v),spent-old):
                for before in halves(j-1,old,up,vp):
                    choices.add(before|(label<<(2*(j-1))))
        return tuple(choices)
    @lru_cache(None)
    def reverse_east(bits):
        return sum(((bits>>(2*i))&3)<<(2*(32-i)) for i in range(15))
    results=[]
    for total,root in zip((4,5),roots):
        produced=set();counts=[]
        for west in range(2,total-1):
            for east in range(2,total-west+1):
                rest=total-west-east
                count,live,_=seam(d,front[16][west],front[15][east],rest)
                counts.append([west,east,rest,count])
                for u,v,p,q in live:
                    us=u|q;vs=v|p
                    over=(us>>h)<<(2*16)|(vs>>h)<<(2*17)
                    for a in halves(16,west,u,v):
                        for b in halves(15,east,p,q):
                            word=a|over|reverse_east(b)
                            produced.add(word)
        assert produced==set(enumerate_words(outD,root))
        results.append(dict(cost=total,endpoints=counts,overhangs=len(produced)))
    return dict(layers=results,half_history_keys=halves.cache_info().currsize)

def main():
    mode=sys.argv[1]
    if mode=='make':
        *paths,out=map(Path,sys.argv[2:]);construct(paths,out);return
    weighted,language,out=map(Path,sys.argv[2:])
    start=time.monotonic()
    wc=zlib.decompress(weighted.read_bytes());stats=verify(wc)
    h,B,nodes,levels,F=read(wc);assert (h,B)==(9,3)
    geom=SimpleNamespace(h=h,nodes=nodes,level=levels)
    diagram,(a,b,c,e)=parse(language)
    entries=first_stage(h,F,geom,diagram,(a,b))
    checks=[band_verify(diagram,a,0,2,0),band_verify(diagram,a,c,2,1),
            band_verify(diagram,b,c,2,0),band_verify(diagram,c,e,5,0)]
    reported=set(enumerate_words(diagram,e))
    def physical(x):
        return sum(((x>>(2*i))&1)<<i | ((x>>(2*i+1))&1)<<(33+i) for i in range(33))
    masks=sorted(map(physical,reported))
    assert len(masks)==598
    encoded=''.join(f'{n:017x}\n' for n in masks).encode()
    (out.parent/'physical-five-overhangs.txt').write_bytes(encoded)
    data=dict(upper_geometry=stats,first_band=entries,joint_inclusions=checks,interfaces=len(masks),
         interface_sha256=hashlib.sha256(encoded).hexdigest(),weighted_bytes=weighted.stat().st_size,
         language_bytes=language.stat().st_size,language_sha256=hashlib.sha256(language.read_bytes()).hexdigest(),
         verification_seconds=time.monotonic()-start)
    print(json.dumps(data));out.write_text(json.dumps(data,indent=2)+'\n')
if __name__=='__main__':main()
