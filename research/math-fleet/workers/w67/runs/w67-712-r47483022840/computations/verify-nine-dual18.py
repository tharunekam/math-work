"""Check each exclusion independently, without an optimizer or fixed-width arithmetic."""
import json,base64,sys
from pathlib import Path
pts=[(a,b,c) for a in range(3) for b in range(3) for c in range(3) if (a or b or c)==1]
def det(a,b,c):return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]))%3
pg=[];ex=[]
for m in range(8192):
    if m.bit_count()==3:(ex if det(*[pts[i] for i in range(13) if m>>i&1]) else pg).append(m)
fs=[m for m in range(8192) if m.bit_count()==5];fm=[sum(1<<i for i,t in enumerate(pg) if f&t==t) for f in fs]
assert (len(pg),len(ex),len(fs))==(52,234,1287) and all(fm)
lines={}
for l in Path(sys.argv[1]).read_text().splitlines():
    if not l.startswith('seed='):continue
    v=dict((k,int(t)) for k,t in (p.split('=') for p in l.split()));d=v['seed'];assert d.bit_count()==9 and d not in lines and v['status'] in (1,-1);lines[d]=v
assert len(lines)==447865 and sum(v['orbit'] for v in lines.values())==2475639712
incidence={f:[e for e in ex if e&f==e] for f in fs}
excluded=labels=0
for path in sys.argv[2:]:
    n=label=0
    for l in Path(path).read_text().splitlines():
        c=json.loads(l);d=c['seed'];v=lines.pop(d);assert v['orbit']==c['orbit'] and c['status']=='excluded'
        rows=[f for f,m in zip(fs,fm) if not m&~d];raw=base64.b64decode(c['weights'],validate=True);width=c['width'];assert width>0
        w=[int.from_bytes(raw[i:i+width],'little') for i in range(0,len(raw),width)]
        assert len(w)==len(rows)==c['rows']==v['rows'] and len(raw)==width*len(w)
        loads={e:0 for e in ex}
        for f,x in zip(rows,w):
            for e in incidence[f]:loads[e]+=x
        b=max(loads.values())
        assert b==c['bound'] and sum(w)==c['weight_sum'] and sum(w)>18*b
        n+=1;label+=v['orbit']
    excluded+=n;labels+=label;print(path,'verified',n,'labelled',label)
print('total',excluded,'excluded labels',labels,'remaining',len(lines),'remaining labels',sum(v['orbit'] for v in lines.values()))
Path('nine18-filtered.stdout').write_text(''.join(' '.join(f'{k}={x}' for k,x in v.items())+'\n' for v in lines.values()))
