"""Check twelve five-digit splits by unions of rectangles of orderings."""
from functools import cache
from itertools import combinations, permutations
from math import factorial
from pathlib import Path
from random import Random
import json

base=Path(__file__).resolve().parent
packed=json.loads((base/'cover-templates.json').read_text())
def decode(code):
    rank,ci=divmod(code,1024); rem=list(range(10));co=0;z=[];b=[]
    for a in range(10):
        j,rank=divmod(rank,factorial(9-a));b.append(rem.pop(j))
        out,digit=divmod(a+b[-1]+((ci>>a)&1),10);co|=out<<a;z.append(digit)
    ds=set(z)
    assert ds|{1}==set(range(10)) and sorted(b)==list(range(10))
    end=int(1 not in ds)
    lead=sum(1<<a for a in range(1,10) if b[a]!=0 and (end or z[a]!=0))
    return ci,co,end,lead
templates=[decode(x) for x in packed]
orders=list(permutations(range(5)))
@cache
def half(ci,co,start,end,allowed):
    result=0
    for j,order in enumerate(orders):
        c=start
        for d in order:
            if c!=((ci>>d)&1):break
            c=(co>>d)&1
        else:
            if c==end and ((allowed>>order[-1])&1):result|=1<<j
    return result
@cache
def spread(p):
    return sum(1<<(128*j) for j in range(120) if (p>>j)&1)
def project(mask,digits):
    return sum(((mask>>a)&1)<<i for i,a in enumerate(digits))
splits=Random(29257043).sample(list(combinations(range(10),5)),12);out=[]
for low in splits:
    high=sorted(set(range(10))-set(low)); lm=sum(1<<x for x in low)
    eligible=sum(1<<j for j,order in enumerate(orders) if high[order[-1]]!=0)
    area=0;rectangles=0
    for ci,co,end,last in templates:
        mid=(co&lm).bit_count()-(ci&lm).bit_count()
        if mid not in (0,1):continue
        p=half(project(ci,low),project(co,low),0,mid,31)
        q=half(project(ci,high),project(co,high),mid,end,project(last,high))
        if p and q:
            rectangles+=1;area |= spread(p)*q
    domain=spread(2**120-1)*eligible
    assert area & ~domain == 0
    out.append({'low':list(low),'covered':area.bit_count(),'total':domain.bit_count(),'nonempty_rectangles':rectangles})
print(json.dumps({'splits':out,'covered':sum(x['covered'] for x in out),'inputs_represented':sum(x['total'] for x in out),
                  'halfmask_distinct_computed':half.cache_info().currsize,'templates':len(templates)},indent=1))
