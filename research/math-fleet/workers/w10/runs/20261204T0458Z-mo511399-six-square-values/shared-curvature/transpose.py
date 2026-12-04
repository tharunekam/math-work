"""Join primitive witness ratios and test all scaled disjoint six-input transposes."""
from pathlib import Path
from collections import defaultdict,Counter
from itertools import combinations
from math import prod,isqrt,gcd
import gzip,json,sys,hashlib
from reconstruct import fractions
D=Path(__file__).resolve().parent;R=D.parent
sys.path.insert(0,str(R/'regular-family-search'))
from generate import curve
def go():
    models=defaultdict(set);origins=Counter()
    def add(abc,w,source):
        if len(abc)!=3 or not 0<min(abc) or len(set(abc))!=3:return
        abc=tuple(sorted(abc));g=gcd(*abc);prim=tuple(c//g for c in abc)
        vals=set(int(x) for x in w if isinstance(x,int) and x>0)
        if not vals or any(isqrt(prod(c*x+1 for c in abc))**2!=prod(c*x+1 for c in abc)for x in vals):return
        models[prim].update(x*g for x in vals);origins[str(source)]+=1
    for loc in ['elliptic-search','independent-route','regular-family-search','rectangle-results','coefficient-ap']:
        for p in sorted((R/loc).glob('*.tsv')):
            for ln in p.read_text().splitlines():
                row=ln.split()
                if len(row)<5:continue
                if row[0] in ('sadowski4','andrasek4','pell4','double'):
                    k=int(row[1]);cc=curve(row[0],k)
                    if cc is not None and len(row)==5+int(row[4]):
                        add((1,cc[0],cc[1]),list(map(int,row[5:])),loc+'/'+p.name)
                else:
                    try:ints=list(map(int,row))
                    except ValueError:continue
                    if len(ints)==4+ints[3]:add(ints[:3],ints[4:],loc+'/'+p.name)
    def read(z,src):
        if isinstance(z,list):
            for row in z:read(row,src)
        if isinstance(z,dict):
            abc=next((z.get(k)for k in ['abc','triple','coeffs'] if isinstance(z.get(k),list) and len(z[k])==3 and all(isinstance(i,int)for i in z[k])),None)
            if abc:
                for name in ['all_x','all_positive','all_positive_inputs','positive_inputs','seed_xs','seed','known','xs','x']:
                    if isinstance(z.get(name),list):add(abc,z[name],src)
            for k in ['results','rows','models','found','records']:
                if k in z:read(z[k],src)
    sourcepaths=[R/'four-family-jumps/receipts.json.gz',R/'generalized-four-CF/all-results.json.gz',R/'coefficient-ap/pell-chart-results.json']
    for loc in ['elliptic-search','jurasic-2026','four-family-jumps','pell-specializations']:
        for p in sorted((R/loc).rglob('*.json')):
            if p.stat().st_size<200000:sourcepaths.append(p)
    for p in sourcepaths:
        z=json.loads(gzip.decompress(p.read_bytes()) if p.suffix=='.gz' else p.read_bytes())
        read(z,str(p.relative_to(R)).split('/')[0]+'/'+(p.name if p.parent.parent==R else p.parent.name))
    marks={a:sorted(xs)for a,xs in models.items() if len(xs)>=3}
    # Store exactly what was compared so that this comparison is reproducible even
    # if future research independently expands the source corpus.
    frozen=''.join(' '.join(map(str,[*a,len(xs),*xs]))+'\n'for a,xs in sorted(marks.items()))
    (D/'transpose-marks.tsv.gz').write_bytes(gzip.compress(frozen.encode(),mtime=0))
    sigs=defaultdict(set)
    for a,xs in marks.items():
        for triple in combinations(xs,3):
            g=gcd(*triple);sig=tuple(x//g for x in triple);sigs[sig].add((a,g))
    cnt=Counter();metadata=[]
    for p,sets in sigs.items():
        for (a,u),(b,v) in combinations(sorted(sets),2):
            g=gcd(u,v);A=tuple(x*(u//g)for x in a);B=tuple(x*(v//g)for x in b)
            if set(A)&set(B):continue
            abc=tuple(i*g for i in p);cnt['disjoint_shared_three']+=1
            ok=[isqrt(prod(c*x+1 for c in abc))**2==prod(c*x+1 for c in abc)for x in [*A,*B]]
            cnt['transposed_row_squares_'+str(sum(ok))]+=1
            q=fractions(A,B);classic=(sum(abc),sum(x*y for x,y in combinations(abc,2)),prod(abc))
            if q and q[3:]==classic:
                assert all(ok);cnt['reconstructed_split_and_six']+=1
            metadata.append(dict(abc=abc,left=A,right=B,root_checks=ok,shared_curvature_match=bool(q and q[3:]==classic)))
    out=dict(verified_primitive_models=len(marks),three_subsets=sum(len(v)for v in sigs.values()),distinct_primitive_witness_ratios=len(sigs),
        verified_curve_list_sha256=hashlib.sha256(frozen.encode()).hexdigest(),input_count_by_witness_count=dict(Counter(map(len,marks.values()))),counts=dict(cnt),compared_pairs=metadata)
    (D/'transpose-results.json').write_text(json.dumps(out,indent=2)+'\n');print(out)
if __name__=='__main__':go()
