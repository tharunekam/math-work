"""Convert exact five-hit exception tables into necessary top-layer cover sizes."""
from importlib.machinery import SourceFileLoader
from pathlib import Path
import argparse, json
from collections import Counter

here=Path(__file__).resolve().parent
fib=SourceFileLoader('w47_exceptional_fibres',str(here/'exceptional-fibres.py')).load_module()


def analyze(file):
    j=json.loads(file.read_text())
    q=j['q']
    by_p={}
    caps={}
    for sign, values in j['exact_exceptions'].items():
        levels={}
        for raw,cap in values.items():
            p=int(raw)
            if p not in by_p:
                n=fib.squared_alpha_order(p)
                e=0
                while n%q==0:
                    n//=q;e+=1
                assert e>0
                by_p[p]=e
            levels.setdefault(by_p[p],[]).append((cap,p))
        caps[sign]=levels
    out={}
    largest=max(by_p.values(),default=0)
    for e in range(1,largest+2):
        out[e]={}
        for sign in ('-5','5'):
            entries=sorted(caps[sign].get(e,[]),reverse=True)
            grid=0
            for i in range((q*q+3)//4):
                grid+=entries[i][0] if i<len(entries) else 4
                if grid>=q*q:break
            out[e][sign]={'minimum_active':i+1,'first_sufficient_capacity':grid,
                          'exceptional_capacities':dict(sorted(Counter(x for x,_ in entries).items()))}
        out[e]['uniform_minimum']=min(out[e][s]['minimum_active'] for s in ('-5','5'))
    return {'q':q,'largest_exceptional_valuation':largest,'last_layer_row_also_applies_to_all_larger_e':True,
            'layers':out,'maximum_by_sign':{s:max([4]+list(j['exact_exceptions'][s].values())) for s in ('-5','5')}}


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('inputs',nargs='+',type=Path)
    ap.add_argument('-o','--output',required=True,type=Path)
    a=ap.parse_args()
    r=[analyze(p) for p in a.inputs]
    a.output.write_text(json.dumps(r,indent=2)+'\n')
    for x in r:print(x['q'],x['maximum_by_sign'],[(e,d['uniform_minimum']) for e,d in x['layers'].items()])
