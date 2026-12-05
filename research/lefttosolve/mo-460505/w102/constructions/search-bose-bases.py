"""Test finite Bose row models before doing any vector-host placement.

Build the shared checker with g++ -O3 -std=c++17 -fPIC -shared
check-partial-hulls.cpp -o /tmp/check-partial-hulls.so. A completed trial checks
every translation class of unordered triangles, or records the checker's first
incompatible forced hull. Absent pairs remain unspecified.
"""
import argparse, ctypes, hashlib, json, random, runpy
from collections import Counter
from itertools import combinations
from pathlib import Path

root=Path(__file__).parent
bose=runpy.run_path(str(root/'bose-fragment.py'))
classes=json.loads((root/'sidon-nine.json').read_text())

def label(v):return sum(x*3**i for i,x in enumerate(reversed(v)))

def run(spec_count, embeddings, seed, libpath, outfile):
    rng=random.Random(seed);bose['rng'].seed(seed)
    binary=ctypes.CDLL(str(libpath));binary.check_partial.argtypes=[ctypes.POINTER(ctypes.c_short),ctypes.POINTER(ctypes.c_int)]
    types=[]
    for code in classes:
        for i,rep in enumerate(code['representatives']):
            K=bose['sidon_points'](code,rep)
            if code['affine_dimension']==5:K=[p+(0,) for p in K]
            types.append((f"{code['affine_dimension']}.{i}",K))
    report={'seed':seed,'requested_designs':spec_count,'embeddings_per_type_per_design':embeddings,'designs_examined':0,
        'designs_with_all_hulls_27':0,'trials':0,'types':{},'survivors':[],'first_obstruction_by_type':{}}
    digest=hashlib.sha256();hist=Counter()
    while report['designs_with_all_hulls_27']<spec_count:
        spec=bose['bose_design'](set(range(9)));report['designs_examined']+=1
        if bose['joins_and_hulls'](spec)!={3:117,27:2808}:continue
        d=report['designs_with_all_hulls_27'];report['designs_with_all_hulls_27']+=1
        for k,K0 in types:
            for trial in range(embeddings):
                K=K0[:];rng.shuffle(K);phase=[rng.randrange(3)for _ in K]
                D=(ctypes.c_short*2187)(*([-1]*2187));D[1]=D[2]=0; support_holes=[]
                for a,b,c in spec:
                    t=(K[a]+(phase[a],),K[b]+(phase[b],),K[c]+((phase[c]+1)%3,))
                    value=label(tuple(sum(v)%3 for v in zip(*t)))
                    for x in t:
                        for y in t:
                            if x==y:continue
                            diff=label(tuple((i-j)%3 for i,j in zip(x,y)))
                            assert D[diff]==-1
                            D[diff]=value
                w=(ctypes.c_int*3)(); status=binary.check_partial(D,w)
                key='overlarge' if status==1 else 'closed_small' if status==2 else 'passed'
                hist[k,key]+=1; report['trials']+=1
                digest.update(f'{d},{k},{trial},{status},{w[0]},{w[1]},{w[2]}\n'.encode())
                if status and k not in report['first_obstruction_by_type']:
                    report['first_obstruction_by_type'][k]={'model':d,'embedding':trial,'seed':[0,w[0],w[1]],'forced_size':w[2]}
                if not status:report['survivors'].append({'type':k,'model':d,'embedding':trial,'rows':K,'phases':phase,'specification':spec})
        report['types']={k:{name:hist[k,name] for name in ('overlarge','closed_small','passed')}for k,_ in types}
        report['ordered_witness_sha256']=digest.hexdigest();outfile.write_text(json.dumps(report,indent=2)+'\n')
        print(f"Bose row designs {d+1}, tested {report['trials']}, passed {len(report['survivors'])}",flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--designs',type=int,default=4);p.add_argument('--embeddings',type=int,default=5);p.add_argument('--seed',type=int,default=460505);p.add_argument('--library',type=Path,default=Path('/tmp/check-partial-hulls.so'));p.add_argument('--output',type=Path,default=root/'bose-base-screen.json');a=p.parse_args();run(a.designs,a.embeddings,a.seed,a.library,a.output)
