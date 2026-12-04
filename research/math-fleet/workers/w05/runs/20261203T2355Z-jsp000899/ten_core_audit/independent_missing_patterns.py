"""Exact real witnesses and forced bisectors for the two final ten-site patterns."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path

BASE=Path(__file__).resolve().parents[1]
PAIRS=list(combinations(range(10),2))

def add(a,b):return (a[0]+b[0],a[1]+b[1])
def neg(a):return (-a[0],-a[1])
def sub(a,b):return add(a,neg(b))
def mul(a,b):return (a[0]*b[0]+3*a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def times(a,n):return (a[0]*n,a[1]*n)
def norm(p,q):
    x=sub(p[0],q[0])
    y=sub(p[1],q[1])
    return add(mul(x,x),mul(y,y))
def matrix(word):
    out=[[None]*10 for _ in range(10)]
    for (i,j),c in zip(PAIRS,word):out[i][j]=out[j][i]=c
    return out
def invariant(M):
    freq=Counter(M[i][j] for i,j in PAIRS)
    colors=set(freq)
    degrees=[Counter(M[i][j] for j in range(10) if i!=j) for i in range(10)]
    return tuple(sorted(freq.values())),tuple(sorted(tuple(sorted((freq[c],v[c]) for c in colors)) for v in degrees))
def old_matrix(row):
    if 'matrix' in row:return row['matrix']
    p=row['points']
    def q(i,j):
        x,y=p[i][0]-p[j][0],p[i][1]-p[j][1]
        return x*x+x*y+y*y
    return matrix([q(i,j) for i,j in PAIRS])
def collinear_apices(M):
    out=[]
    for a,b in PAIRS:
        hits=[i for i in range(10) if i not in (a,b) and M[a][i]==M[b][i]]
        if len(hits)>=3:out.append({"base":[a,b],"apices":hits,"equal_labels":[M[a][i] for i in hits]})
    return out
def from_normalized_lengths(M):
    palette=[(3,0),(4,-1),(2,1),(2,-1),(2,0),(1,0)]
    zero=(0,0)
    one=(1,0)
    def ds(i,j):return zero if i==j else palette[M[i][j]]
    half=Fraction(1,2)
    x=[times(sub(add(one,ds(0,i)),ds(2,i)),half) for i in range(10)]
    y=[sub(sub(add(ds(0,1),ds(0,i)),ds(1,i)),times(mul(x[1],a),2)) for i,a in enumerate(x)]
    return list(zip(x,y)),palette
def alt_second():
    p=[((0,0),(2,-1)),((-2,1),(-1,1)),((-1,1),(1,0)),((-1,0),(0,0)),((0,0),(-2,1)),((1,-1),(1,0)),((0,0),(0,1)),((1,0),(0,0)),((-3,2),(0,0)),((-2,1),(3,-1))]
    labels=[(24,-12),(44,-24),(4,0),(28,-16),(16,-8),(8,-4)]
    return p,labels
def check_model(M,sites,palette):
    assert len(set(sites))==10 and (0,0) not in palette and len(set(palette))==6
    assert all(norm(sites[i],sites[j])==palette[M[i][j]] for i,j in PAIRS)
    return {"basis":"1,sqrt(3)","points":[[[str(a),str(b)] for a,b in p] for p in sites],"palette":[list(v) for v in palette],"squared_distances_verified":len(PAIRS)}
def main():
    old=json.loads((BASE/'ten_point_cores/reconstructed.json').read_text())
    inputs=[json.loads(z)['key'] for z in (BASE/'nine_card_gluing/validated_field10.jsonl').read_text().splitlines()]
    xs=[matrix(w) for w in inputs]
    inv=[invariant(old_matrix(row)) for row in old]
    oldcolors=[v[0] for v in inv]
    assert len(inv)==len(set(inv))==226
    output=[]
    for M,w in zip(xs,inputs):
        key=invariant(M)
        assert key[0] not in oldcolors
        output.append({"word":''.join(map(str,w)),"six_color_counts":key[0],"rank_witness":check_model(M,*from_normalized_lengths(M)),"forced_bisectors":collinear_apices(M)})
        inv.append(key)
    assert len(set(inv))==228
    output[1]['independently_derived_second_model']=check_model(xs[1],*alt_second())
    assert any(o['base']==[3,7] and o['apices']==[0,4,6] for o in output[1]['forced_bisectors'])
    return {"inequivalent_old":226,"inequivalent_total":228,"new":output}
if __name__=='__main__':print(json.dumps(main(),indent=2,sort_keys=True))
