"""Recognize translated planes by a shared triple whose signed sum is impossible."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
import base64,collections,itertools,json,zlib

base=Path(__file__).resolve().parent
g=SourceFileLoader('field',str(base/'project-boundary.py')).load_module()
def loadmask(path):
    r=json.loads(path.read_bytes())
    m=zlib.decompress(base64.b64decode(r['bitmask_zlib_base64']))
    assert g.digest(m)==r['bitmask_sha256']
    return m
def main():
    mask=loadmask(base/'verified-single-hulls/all-3481.json')
    init=(base/'signed-1559184.bin').read_bytes()
    flags=(base/'physical-1352-saturated.u8').read_bytes()
    assert g.digest(flags)=='155cedd988dac3abf156017a33bb0b325e9c3ec94fe4a48b4015e234eb3198e9'
    assert g.digest(init)=='e1eec3dfea67472965a0001902cbd9e03f80cdec8a14aa44a6cecd5946d50590'
    known=dict(tuple(map(int,l.split())) for l in (base/'known.tsv').read_bytes().splitlines())
    groups=collections.defaultdict(list)
    for m in range(3481):
        pos=[p for p in range(g.N) if flags[m*g.N+p]==1]
        for tri in itertools.combinations(pos,3):
            s=g.add(g.add(tri[0],tri[1]),tri[2])
            ax=sorted({g.rep[g.add(x,g.neg[y])] for x,y in itertools.combinations(tri,2)})
            if any(x in known for x in ax) or any(g.masked(init,x*g.N+s) for x in ax):
                continue
            if not any(g.masked(mask,x*g.N+s) for x in ax):
                continue
            k=ax[0]*g.N+s
            for x in tri:
                shape=tuple(sorted(g.add(y,g.neg[x]) for y in tri if y!=x))
                groups[shape].append((m,x,k))
    edges={}
    for shape,items in groups.items():
        for (m,x,k),(n,y,k2) in itertools.combinations(items,2):
            assert k==k2
            t=g.add(y,g.neg[x])
            if (m,n,t)>(n,m,g.neg[t]):
                m,n,x,y,t=n,m,y,x,g.neg[t]
            if m==n and not t:continue
            edges.setdefault((m,n,t),dict(source=m,target=n,shift=t,source_triple=[x,*[g.add(x,u) for u in shape]],signed_key=k))
    contradictions=[];transfers=[];periods=[]
    for (m,n,t),row in sorted(edges.items()):
        if m==n==2 and t:
            periods.append(row)
        for x in range(g.N):
            y=g.add(x,t)
            a,b=flags[m*g.N+x],flags[n*g.N+y]
            if a and b and a!=b:
                contradictions.append([row,x,y,a,b])
                break
            if bool(a)!=bool(b):
                transfers.append([m,n,t,x,y,a,b])
    out=dict(condition='Native 7#1352',flags_sha256=g.digest(flags),signed_input=g.digest(mask),previous_mask=g.digest(init),eligible_shapes=len(groups),new_noncollinear_alignments=list(edges.values()),transfers=transfers,direct_contradictions=contradictions,forbidden_P1_periods=periods)
    (base/'qualified-translated-alignments.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(len(edges),len(transfers),len(contradictions),len(periods))
if __name__=='__main__':main()
