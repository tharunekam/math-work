"""Identify one efficiently enumerable norm leg on unclosed Sadowski fibers."""
from itertools import combinations
from math import prod
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
from sympy import factorint
from special_fiber_rank import gp
import json,subprocess,sys
root=Path(__file__).resolve().parent
def run(tag):
    t=int(tag.removeprefix('reflected-'))
    if tag.startswith('reflected-'):
        rec=json.loads((root/f'reflected-family-{t}.json').read_bytes())
        abc=rec['coefficients'];ds=rec['unresolved']
    else:
        abc=[1,12*t+7,12*t*t+19*t+8];s=next(r for r in json.loads((root/'integral-classes.json').read_bytes()) if r['t']==t);ds=[z['squarefree'] for z in s['classes']]
    @lru_cache(maxsize=None)
    def sf(n):return frozenset(p for p,e in factorint(n).items() if e%2)
    fields={}
    for j,d in enumerate(ds):
        for k,l in combinations(range(3),2):
            D=int(prod(sf(abc[k])^sf(abc[l])^sf(d[3-k-l])));fields.setdefault(D,[]).append((j,k,l))
    def est(D):
        if D==1:return [D,0]
        cache=root/f'regulator-D-{D}.json'
        if cache.is_file():return json.loads(cache.read_bytes())
        try:
            prog=f'print(ceil(quadregulator(4*{D})/log(2)));\n'
            p=subprocess.run([str(gp),'-fq','-s','96000000'],input=prog,text=True,capture_output=True,check=True,timeout=100)
            if p.stderr or not p.stdout.strip():return [D,None]
            r=[D,int(p.stdout)];cache.write_text(json.dumps(r));return r
        except subprocess.TimeoutExpired:return [D,None]
    with ThreadPoolExecutor(2) as e:
        vals=dict(e.map(est,sorted(fields)))
    rows=[[] for d in ds]
    for D,ix in fields.items():
        for j,k,l in ix:rows[j].append([vals[D],D,k,l])
    for r in rows:r.sort(key=lambda x:x[0] if x[0] is not None else 10**50)
    print(tag,[v[0][:2] for v in rows],flush=True)
    out=dict(tag=tag,abc=abc,classes=ds,legs=rows);(root/f'fiber-regulator-{tag}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':run(sys.argv[1])
