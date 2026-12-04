"""Convert the checked cofactor tables to cyclic coordinates and align curve points."""
from pathlib import Path
import json,math
from cells import getcells
HERE=Path(__file__).resolve().parent

def cyclic(p,ell,i):
    if (p,ell)!=(401,2):return i
    return (20*(i%8)+6*(i//8%2)+i//16)%32

def data():
    res={}
    for p,ells in [(71,[2,5,7,11]),(401,[2,3,5,23])]:
        order=[];cols=[[] for _ in range(6)];rows={v:[] for v in getcells(p)}
        for ell in ells:
            records=[(t,json.loads(v)) for t,v in (l.split(' ',1) for l in (HERE/f'p{p}k{ell}.txt').read_text().splitlines())]
            g=records[0][1];assert records[0][0]=='GROUP' and g[:2]==[p,ell] and g[2]==g[3]
            order.append(g[2]);imgs=[cyclic(p,ell,i) for i in g[5]]
            assert sorted(cyclic(p,ell,i) for i in range(g[2]))==list(range(g[2]))
            for j,(ordj,vj) in enumerate(g[4]):
                assert (ordj*imgs[j]-cyclic(p,ell,vj))%g[2]==0
            for col,v in zip(cols,imgs,strict=True):col.append(v)
            assert [tuple(a) for tag,(a,_) in records[1:] if tag=='CELL']==list(rows)
            for tag,(cell,i) in records[1:]:
                assert tag=='CELL' and 0<=i<g[2];rows[tuple(cell)].append(cyclic(p,ell,i))
        res[p]=dict(factor_orders=order,generator_columns=cols,cells_and_complete_coordinates=[[r,v] for r,v in rows.items()],
                    allowed=sorted({tuple(v) for v in rows.values()}))
    return res

def projected(obj,m,N):
    mod=[math.gcd(N,n) for n in obj['factor_orders']]
    vals=[sum(k*col[j] for k,col in zip(m,obj['generator_columns'],strict=True))%d for j,d in enumerate(mod)]
    return [list(c) for c,w in obj['cells_and_complete_coordinates'] if all((a-b)%d==0 for a,b,d in zip(w,vals,mod,strict=True))]

if __name__=='__main__':
    dat=data()
    (HERE/'coupled.json').write_text(json.dumps(dat,indent=2)+'\n')
    wins=[json.loads(l) for l in (HERE/'../witness6048/witnesses.jsonl').read_text().splitlines()]
    print(json.dumps({p:{'orders':d['factor_orders'],'columns':d['generator_columns'],'count':len(d['allowed']),
        '6048_compatible':{w['mask']:projected(d,w['coefficients'],6048) for w in wins}} for p,d in dat.items()},indent=2))
