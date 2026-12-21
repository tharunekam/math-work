"""Find explicit positive nested witnesses among divisors of shifted integers."""
from pathlib import Path
import json
from sympy import divisors

def shifted(k):
    if k == 0:
        return {'k':0,'unit':True}
    p = 278460*k+1
    for F in range(4, 250000, 5):
        for q in divisors((p+F)//5):
            q = int(q)
            if (q+1)%F:
                continue
            s = (q+1)//F
            v = (p+F)//(5*q)
            d = 5*s*v-1
            if min(s,v,d)<=0 or (s*p+1)%d or (d+1)%(5*s):
                raise ArithmeticError((k,F,q,s,v,d))
            return {'k':k,'offset':F,'q':q,'v':v,'s':s,'d':d}
    return None

def main():
    base=Path('pure-output')
    for fn in sorted(base.glob('shard-*.json')):
        data=json.loads(fn.read_text())
        target=base/f"shifted-{data['shard']}.json"
        if target.exists():
            continue
        w=[shifted(k) for k in data['missing']]
        target.write_text(json.dumps(w,separators=(',',':'))+'\n')
        print(data['shard'],len(w),sum(x is None for x in w),max((x['offset'] for x in w if x and 'offset' in x),default=0),flush=True)
if __name__=='__main__':
    main()
