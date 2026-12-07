"""Classify finite group packings by all automorphisms, verified using G/2G."""
from itertools import product
from collections import Counter
from pathlib import Path
import json
from count import Group,MODS

here=Path(__file__).resolve().parent
def automorphisms(G):
    opts=[[x for x,d in enumerate(G.digits) if all((size*z)%m==0 for m,z in zip(G.mods,d))] for size in G.mods]
    parity=[sum((d%2)<<j for j,d in enumerate(ds)) for ds in G.digits]
    for basis in product(*opts):
        S={0}
        for x in basis:
            v=parity[x]
            if v in S:break
            S|={a^v for a in S}
        else:
            out=[0]*32
            for x in range(1,32):
                j=next(i for i,d in enumerate(G.digits[x]) if d)
                out[x]=G.table[out[x-G.steps[j]]][basis[j]]
            assert len(set(out))==32
            yield out

def main():
    for dims in MODS:
        G=Group(dims);cnt,designs=G.count(True);rem=set(designs)
        assert len(rem)==len(designs)==cnt['total']
        af=list(automorphisms(G))
        cls=[]
        if rem:
            fidx={r[0]:i for i,r in enumerate(G.full)}
            sidx={r[0]:i for i,r in enumerate(G.sub)}
            def normalize(t):
                return min(tuple(sorted(G.table[z][G.neg[x]] for z in t)) for x in t)
            # Only build the transporter on the full orbits actually used.
            fseen=set(i for s,fs in rem for i in fs)
            sseen=set(i for ss,f in rem for i in ss)
            image=[({i:sidx[tuple(sorted(g[k] for k in G.sub[i][0]))] for i in sseen},
                    {i:fidx[normalize([g[k] for k in G.full[i][0]])] for i in fseen})
                   for g in af]
            while rem:
                ss,fs=min(rem)
                orbit={(tuple(sorted(p[i] for i in ss)),tuple(sorted(q[i] for i in fs))) for p,q in image}
                assert orbit<=rem;rem-=orbit
                cls.append({'id':len(cls),'coset_subgroups':[G.sub[i][0] for i in ss],
                  'full_bases':[G.full[i][0] for i in fs],'labelled_orbit_size':len(orbit),
                  'automorphism_stabilizer':len(af)//len(orbit)})
        out={**cnt,'automorphisms':len(af),'classes':cls}
        target=here/('classes-'+'x'.join(map(str,dims))+'.json')
        target.write_text(json.dumps(out,indent=2)+'\n')
        print(dims,len(af),len(cls),dict(Counter(r['labelled_orbit_size'] for r in cls)),flush=True)
if __name__=='__main__':main()
