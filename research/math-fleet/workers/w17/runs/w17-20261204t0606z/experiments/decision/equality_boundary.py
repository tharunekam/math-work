"""End-to-end external check of Vega's alpha=2/5 equality support classification.

Dependencies in this directory: equality_face.py, equality_augment.py,
support_core_maps.py, contracted_cover.cpp. Requires Python 3, libz3.so.4,
and a C++17 compiler. This computation does not invoke Lean.
"""
import ast
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import itertools
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from equality_face import MAX_BLOW,N,MEM
from support_core_maps import H,C,onto

HERE=Path(__file__).resolve().parent
def run(*args):
    p=subprocess.run(args,text=True,stdout=subprocess.PIPE,check=True,cwd=HERE)
    return p.stdout

def c5map(S):
    order=sorted(MEM(S),key=lambda v:-(N[v]&S).bit_count())
    color={}
    def rec(k):
        if k==len(order):return color.copy()
        u=order[k]
        for a in range(5):
            if all(not (N[u]>>v&1) or (a-b)%5 in (1,4) for v,b in color.items()):
                color[u]=a
                ans=rec(k+1)
                if ans is not None:return ans
                del color[u]
        return None
    return rec(0)

def check_rep(S):
    log=run(sys.executable,'-B','equality_augment.py',str(S))
    assert 'unknown' not in log,log
    if '\nunsat\n' in log:return [S,[]]
    assert '\nsat\n' in log,log
    ok=ast.literal_eval(re.search(r'possible bases (\[.*?\])',log)[1])
    assert ok
    ps=[]
    for I in ok:
        mp=onto(S,I)
        assert mp is not None,(S,I)
        assert set(mp)==set(MEM(S)) and set(mp.values())==set(MEM(H))
        assert sum(1<<x for x in mp if C>>mp[x]&1)==I
        assert all(N[mp[u]]>>mp[v]&1 for u in mp for v in MEM(N[u]&S))
        ps.append([I,[mp[v] for v in MEM(S)]])
    return [S,ps]

def main():
    excluded=[]
    for S in MAX_BLOW:
        col=c5map(S);assert col is not None and set(col)==set(MEM(S))
        assert all((col[u]-col[v])%5 in (1,4) for u in col for v in MEM(N[u]&S))
        excluded.append([S,[col[v] for v in MEM(S)]])
    log=run(sys.executable,'-B','equality_face.py','--base','0','--no-side',
            '--list-supports','--iterations','2000','--timeout','60000')
    masks=[int(m[1]) for l in log.splitlines() if (m:=re.match(r'support \d+ (\d+) size \d+',l))]
    assert log.splitlines()[-1]==f'result unsat step {len(masks)}',log[-1000:]
    with ThreadPoolExecutor(max_workers=3) as pool:reps=list(pool.map(check_rep,masks))
    counts=Counter()
    for S in range(1<<16):
        rows={N[v]&S for v in MEM(S)}
        if len(rows)!=5:continue
        # Distinct open neighborhoods are the false-twin classes. Their quotient
        # is loopless and has degree 2 at every vertex, hence is C5 on five
        # vertices (the given graph has no triangle).
        if all(len({N[u]&S for u in MEM(r)})==2 for r in rows):counts[S.bit_count()]+=1
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        exe=str(Path(tmp)/'cover')
        run('g++','-std=c++17','-O3','-Wall','-Wextra','contracted_cover.cpp','-o',exe)
        interval=[run(exe,'0','3999','5000000',str(j),'5').splitlines()[-1] for j in (3,4)]
        assert all(s.endswith('unresolved 0 certified 1') for s in interval)
    obj={'kind':'external exact computation, no Lean invocation','neighborMasks':N,'core':H,'cellMask':C,
         'excludedC5Homomorphisms':excluded,'supportRepresentatives':reps,
         'numberOfOrbitsBySize':dict(Counter(s.bit_count() for s in masks)),
         'numberOfMapsBySize':dict((k,sum(len(xs) for s,xs in reps if s.bit_count()==k)) for k in range(9,13)),
         'linearQueryFinal':log.splitlines()[-1], 'intervalReceipts':interval,
         'completeC5SupportsBySize':dict(counts)}
    print(json.dumps(obj,sort_keys=True,separators=(',',':')))

if __name__=='__main__':main()
