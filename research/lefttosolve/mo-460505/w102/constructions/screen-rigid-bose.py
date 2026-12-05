"""Test all Bose square survivors on all 50 classified Sidon row types, with labelled embeddings.

Binary input is check-partial-hulls.cpp compiled as the shared library specified below.
Preliminary abstract-plane generation is required before any ambient embedding test.
"""
from pathlib import Path
from itertools import combinations
from collections import Counter
import argparse,ctypes,hashlib,json,random,runpy
root=Path(__file__).parent
b=runpy.run_path(str(root/'bose-fragment.py'));old=runpy.run_path(str(root/'search-bose-bases.py'))

def specifications():
    factors=(root/'k10-factorizations.txt').read_text().splitlines();j=json.loads((root/'all-bose-result.json').read_text())
    for n,inf in j['survivors']:
        fs=[[(int(t[k]),int(t[k+1]))for k in range(0,len(t),2)]for t in factors[n].split()];labels={x:i for i,x in enumerate(sorted(set(range(10))-{inf}))};spec=[]
        for f in fs:
            c,=[a if b==inf else b for a,b in f if inf in (a,b)]
            for x,y in f:
                if inf not in (x,y):spec.append((labels[x],labels[y],labels[c]))
        yield n,inf,spec

def main(count,seed,out):
    rng=random.Random(seed);z=ctypes.CDLL('/tmp/check-partial-hulls.so');z.check_partial.argtypes=[ctypes.POINTER(ctypes.c_short),ctypes.POINTER(ctypes.c_int)]
    code=json.loads((root/'sidon-nine.json').read_text());types=[];label=old['label']
    for c in code:
        for i,r in enumerate(c['representatives']):
            K=b['sidon_points'](c,r);pad=6-c['affine_dimension'];K=[p+(0,)*pad for p in K]
            types.append((f"{c['affine_dimension']}.{i}",K))
    report={'embeddings_per_type_per_model':count,'seed':seed,'all_types':50,'models':[], 'survivors':[]};dig=hashlib.sha256()
    for n,inf,spec in specifications():
        rec={'factorization':n,'infinity':inf};report['models'].append(rec);h=b['joins_and_hulls'](spec)
        if h!={3:117,27:2808}:
            rec['rejected_nonplane']=dict(h);print(n,inf,'proper subsystem',dict(h),flush=True);continue
        hist=Counter();bytype={}
        for k,K0 in types:
            counts=Counter()
            for trial in range(count):
                K=K0[:];rng.shuffle(K);phase=[rng.randrange(3)for _ in K];D=(ctypes.c_short*2187)(*([-1]*2187));D[1]=D[2]=0
                for a,b0,c in spec:
                    t=(K[a]+(phase[a],),K[b0]+(phase[b0],),K[c]+((phase[c]+1)%3,));v=label(tuple(sum(w)%3 for w in zip(*t)))
                    for x in t:
                        for y in t:
                            if x==y:continue
                            dist=label(tuple((i-j)%3 for i,j in zip(x,y)));assert D[dist]<0;D[dist]=v
                w=(ctypes.c_int*3)();status=z.check_partial(D,w);counts[status]+=1;hist[status]+=1;dig.update(repr((n,inf,k,trial,status,tuple(w))).encode());
                if status==0:
                    row={'factorization':n,'infinity':inf,'type':k,'rows':K,'phases':phase,'specification':spec,'trial':trial};report['survivors'].append(row);print('PASSED',n,inf,k,trial,flush=True)
            bytype[k]=dict(counts)
        rec['outcomes']=dict(hist);rec['by_type']=bytype;print(n,inf,'hulls pass',dict(hist),flush=True)
        report['ordered_witness_sha256']=dig.hexdigest();out.write_text(json.dumps(report,indent=2)+'\n')
    report['ordered_witness_sha256']=dig.hexdigest();out.write_text(json.dumps(report,indent=2)+'\n')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--count',type=int,default=4);p.add_argument('--seed',type=int,default=460505);p.add_argument('--output',type=Path,default=root/'rigid-bose-screen.json');a=p.parse_args();main(a.count,a.seed,a.output)
