"""Audit census controls and recheck all reported positive witnesses by integer squaring."""
import itertools
from collections import Counter
from math import isqrt
from pathlib import Path
import sys

def audit(path, exhaustive=False):
    records={}; histogram={}
    for line in Path(path).read_text().splitlines():
        label,*values=line.split();v=list(map(int,values))
        if label=='bounds': low,high,limit=v
        elif label=='additional_incidences': total,=v
        elif label=='triples': triples,=v
        elif label=='histogram': histogram[v[0]]=v[1]
        elif label=='model':
            r,s,t,count,*marks=v
            assert low<=r<s<t<=high and marks==sorted(set(marks)) and all(1<=x<=limit for x in marks) and len(marks)==count
            roots=[]
            for x in marks:
                prod=((r*r-1)*x+1)*((s*s-1)*x+1)*((t*t-1)*x+1)
                y=isqrt(prod);assert y*y==prod;roots.append(y)
            records[(r,s,t)]=marks
            if count>=4: print('Exact witnesses', (r*r-1,s*s-1,t*t-1),list(zip(marks,roots)))
    assert sum(histogram.values())==triples and sum((k-1)*v for k,v in histogram.items())==total
    assert len(records)==triples-histogram.get(1,0)
    if exhaustive:
        control=Counter()
        for r,s,t in itertools.combinations(range(low,high+1),3):
            a,b,c=(j*j-1 for j in (r,s,t));marks=[]
            for x in range(1,limit+1):
                prod=(1+a*x)*(1+b*x)*(1+c*x)
                if isqrt(prod)**2==prod:marks.append(x)
            assert records.get((r,s,t),[1])==marks
            control[len(marks)]+=1
        assert dict(control)==histogram
    print(path,'OK',histogram,'additional marks',total)
if __name__=='__main__':
    for index,filename in enumerate(sys.argv[1:]): audit(filename,exhaustive=index==0)
