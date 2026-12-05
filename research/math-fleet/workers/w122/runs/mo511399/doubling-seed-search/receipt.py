"""Check interval coverage, mandatory positive controls and every reported square."""
from pathlib import Path
from math import isqrt,prod
import json,re
P=Path(__file__).resolve().parent
def readrow(stem):
    line=(P/(stem+'.log')).read_text().strip()
    assert line and '\n' not in line
    stats={k:int(v) for k,v in re.findall(r'(\w+)=(\d+)(?=\s|$)',line)}
    hits=[list(map(int,s.split())) for s in (P/(stem+'.tsv')).read_text().splitlines()]
    assert len(hits)==stats['additional']
    for v,x,y in hits:
        assert x not in (v,4*v+1)
        assert y*y==(1+x)*(1+(4*v+4)*x)*(1+(4*v+3)**2*x)
    return {'stats':stats,'hits':hits}
def universal(a,b):
    return b-a+1+(b-1)//4-(a-2)//4-(1 if a==1 else 0)
def intervals(data,start,end):
    assert data[0]['x_range'][0]==start and data[-1]['x_range'][1]==end
    for v,w in zip(data,data[1:]):assert w['x_range'][0]==1+v['x_range'][1]
dense=[]
for a,b in [(1,2048),(2049,16384),(16385,32768),(32769,49152),(49153,65536)]:
    stem='first' if a==1 else 'x'+str(a)
    row=readrow(stem);row['x_range']=[a,b]
    assert f'x={a}..{b} v=1..1249999' in (P/(stem+'.log')).read_text()
    assert row['stats']['pairs']==(b-a+1)*1249999
    assert row['stats']['universal']==universal(a,b)
    dense.append(row)
intervals(dense,1,65536)
base=sum((row['hits'] for row in dense),[])
sparse=readrow('sparse')
assert sparse['stats']['universal']==universal(1,2048) and sparse['hits']==base
assert (P/'sparse-streams.log').read_text().strip()==f"streams {sparse['stats']['streams']} candidates {sparse['stats']['candidates']}"
cf=[]
for a,b in [(1,2048),(2049,16384),(16385,32768),(32769,49152),(49153,65536),
            (65537,114688),(114689,163840),(163841,212992),(212993,262144)]:
    stem='cf150' if a==1 else 'cfwide'+str(a)
    row=readrow(stem);row['x_range']=[a,b]
    assert row['stats']['digits']==150 and row['stats']['universal']==universal(a,b)
    cf.append(row)
intervals(cf,1,262144)
tall=readrow('cf2000')
assert tall['stats']['digits']==2000 and tall['stats']['universal']==universal(1,2048)
assert tall['hits']==base
brute=[]
for v in range(1,501):
    for x in range(1,2049):
        n=(1+x)*(1+(4*v+4)*x)*(1+(4*v+3)**2*x)
        if x not in (v,4*v+1) and isqrt(n)**2==n:brute.append([v,x,isqrt(n)])
assert sorted(brute)==sorted(h for h in base if h[0]<=500 and h[1]<=2048)
print(json.dumps({'dense':dense,'sparse':sparse,'continued_fraction_wide':cf,
                  'continued_fraction_tall':tall,'direct_brute_pairs':500*2048},
                 indent=2))
