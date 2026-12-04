"""Remove only two previously proved physical unit-minor configurations."""
from collections import Counter
from pathlib import Path
import json
from single_triple import bits,parity,norm
root=Path(__file__).parent
def rank(rows):
    b={}
    for x in rows:
        while x and x.bit_length()in b:x^=b[x.bit_length()]
        if x:b[x.bit_length()]=x
    return len(b)
def main():
    d=json.loads((root/'stage1.json').read_text());ts=list(map(tuple,d['original_types']));ss=json.loads((root/'stage3.json').read_text())['saturated'];recs=[]
    for m in ss:
        S={ts[i]for i in bits(m)};gains=[v for v in S if not v[0]and sum(bool(x)for x in v)==2 and sum(map(abs,v))==3]
        pair=sorted({q for v in gains for q in range(1,4)if v[q]});rain=[v for v in S if all(v[q]for q in(1,2,3))]
        assert len(gains)==4 and len(pair)==2 and len(rain)==4
        # Some actual triangle has a unit a-coordinate and no rainbow uses a.
        assert any(v[0]==1 for v in S)
        rows=[];removed=[]
        for idx,z in enumerate(d['original_relations']):
            r=z['relation']
            if not any(not(f&~m)for f in z['face_masks']):continue
            nz=[(v,c)for v,c in zip(ts,r)if c]
            monos=[v for v,c in nz if not v[0]and max(map(abs,v))==3]
            if monos:
                gs=[v for v,c in nz if v in gains];rs=[v for v,c in nz if v in rain]
                assert len(nz)==4 and all(abs(c)==1 for v,c in nz)
                assert len(monos)==len(gs)==1 and len(rs)==2 and abs(gs[0][monos[0].index(3)])==1
                removed.append([idx,'monochrome']);continue
            exchange=False
            for focus,other in (pair,pair[::-1]):
                ext=lambda s:tuple(1 if q==0 else 2*s if q==other else 0 for q in range(4))
                if not all(ext(s)in S for s in(-1,1)):continue
                if len(nz)==4 and all(abs(c)==1 and abs(v[focus])==2 and sum(bool(x)for x in v)==2 for v,c in nz):
                    if {next(q for q,x in enumerate(v)if abs(x)==1)for v,c in nz}=={0,other}:exchange=True
            if exchange:removed.append([idx,'exchange']);continue
            rows.append(parity(r))
        rr=rank(rows);required=m.bit_count()-4
        recs.append({'mask':m,'reciprocal_pair':pair,'removed':removed,'remaining_binary_rank':rr,'required':required,'deficit':required-rr})
    out={'orbits':recs,'eliminated':sum(r['deficit']>0 for r in recs),'unresolved':[r['mask']for r in recs if r['deficit']<=0],'deficit_histogram':dict(Counter(r['deficit']for r in recs)),'status':'Finite exclusion relies on the previously reviewed actual exchange and nine-type monochrome tree cuts; full single-triple theorem requires complete independent review.'}
    (root/'stage4.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({k:v for k,v in out.items()if k!='orbits'}))
if __name__=='__main__':main()
