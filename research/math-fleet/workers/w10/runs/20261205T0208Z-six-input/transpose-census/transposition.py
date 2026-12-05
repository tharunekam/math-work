"""Exact transpose of every row and every three-mark subset in the stated inputs."""
import itertools,json,sys
from collections import Counter,defaultdict
from math import gcd,isqrt,prod
from pathlib import Path
D=Path(__file__).resolve().parent; base=D.parent
paths=['unit-slope/full.tsv','unit-slope/projection.jsonl','high-unit/marks.jsonl','high-unit/pell.jsonl','signature/coeff-24000-anchors-12/input-marks.tsv','signature/coeff-24000-anchors-12/pell-100.jsonl','published/table.json']

def read_sources():
    models=defaultdict(set); provenance=defaultdict(set);prior={};counts={}
    for index,path in enumerate(paths):
        count=0
        def put(abc,xs,power=0):
            nonlocal count
            count+=1;abc=tuple(abc)
            assert len(abc)==3 and len(set(abc))==3 and all(a>0 for a in abc)
            for x in xs:
                z=prod(a*x+1 for a in abc);assert x>=1 and isqrt(z)**2==z
            models[abc].update(xs);provenance[abc].add(index)
            if power:prior[abc]=max(prior.get(abc,0),power)
        if path.endswith('.tsv'):
            for line in (base/path).read_text().splitlines():
                if index==0:
                    tag,*values=line.split()
                    if tag!='M':continue
                    b,c,*xs=map(int,values);put([1,b,c],xs)
                else:
                    a,b,c,*xs=map(int,line.split());put([a,b,c],xs)
        else:
            rows=json.loads((base/path).read_bytes()) if path.endswith('table.json') else map(json.loads,(base/path).read_bytes().splitlines())
            for row in rows:
                if row.get('status') not in [None,'completed']:continue
                abc=row.get('abc') or [1,row['b'],row['c']]
                marks=[r[0] if isinstance(r,list) else r for r in row['marks']]
                put(abc,marks,len(str(row.get('bound',0)))-1)
        counts[path]=count
    return models,provenance,prior,counts

def transpose(abc,marks):
    for xs in itertools.combinations(sorted(marks),3):
        g=gcd(*xs);target=tuple(t//g for t in xs)
        ok=[]
        for a in abc:
            x=g*a; z=prod(1+x*t for t in target); y=isqrt(z)
            if y*y==z:ok.append((x,y))
        yield xs,target,ok

def main():
    models,src,prior,counts=read_sources();out=defaultdict(lambda:[set(),[]])
    trials=Counter()
    for abc,marks in sorted(models.items()):
        for xs,target,ok in transpose(abc,marks):
            trials[len(ok)]+=1;out[target][0].update(t for t,y in ok)
            out[target][1].append([abc,xs,sorted(src[abc]),[t for t,y in ok]])
    with (D/'first-generation.jsonl').open('w') as f:
        for target,(known,parents) in sorted(out.items()):
            r=dict(abc=target,inherited=sorted(known),parents=parents,priorPower=prior.get(target,0))
            if r['priorPower']:r['priorMarks']=sorted(models[target])
            f.write(json.dumps(r,separators=(',',':'))+'\n')
    print(json.dumps(dict(sourceRows=counts,mergedCurves=len(models),markedTriples=sum(trials.values()),passingColumns=dict(trials),primitiveTargets=len(out),inheritedHistogram=dict(Counter(len(t[0]) for t in out.values())),priorExact=sum(bool(prior.get(k)) for k in out),maxBits=max(max(a.bit_length() for a in k) for k in out)),separators=(',',':')))
if __name__=='__main__':main()
