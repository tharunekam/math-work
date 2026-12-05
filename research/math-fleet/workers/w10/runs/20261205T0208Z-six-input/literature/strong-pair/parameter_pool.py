"""Test positive and mixed-sign DKP specializations and export bounded group controls."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations
from collections import Counter
import json,sys
from strong import sext,route,root,PUBLISHED
def keyabc(abc):
    a,b,c=abc
    return min(tuple(sorted((a,b)))+(c,),tuple(sorted((-a,-b)))+(-c,))
def main(filename,M):
    src=json.loads(Path(filename).read_bytes());seen={keyabc(PUBLISHED[:3])};stats=Counter();summary=[];work=[]
    for r in src['special']:
        abc=tuple(map(Q,r['abc']));key=keyabc(abc)
        if key in seen:continue
        seen.add(key);stats['primitiveBase']+=1
        for n in range(1,M+1):
            six=sext(abc,n)
            if len(set(six))<6 or not all(six):continue
            st=route(six,n==1);stats['sextuples']+=1
            for s in st:
                stats['rawModels']+=1; stats.update(s['source']);stats['hits']+=len(s['hits'])
                if n==1 and s['k']>2:work.append(dict(uv=r['uv'],n=n,k=s['k'],curve=s['curve']))
            summary.append(dict(uv=r['uv'],n=n,allPositive=all(v>0 for v in six),sourceModels=[{k:v for k,v in s.items() if k not in ['curve','A']} for s in st]))
    print(json.dumps(dict(stats=dict(stats),summary=summary),separators=(',',':')))
    Path('param-curve-input.json').write_text(json.dumps(work,separators=(',',':')))
if __name__=='__main__':main(sys.argv[1],int(sys.argv[2]))
