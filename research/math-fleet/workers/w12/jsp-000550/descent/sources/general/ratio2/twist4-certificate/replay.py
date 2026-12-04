"""Rebuild the coefficient-two, root-class-four contradiction from PARI arithmetic."""
import argparse
import ast
from collections import defaultdict
from fractions import Fraction
from itertools import product
from pathlib import Path
import json
import re
import shutil
import subprocess
import tempfile

ROOT=Path(__file__).resolve().parent
GENERAL=ROOT.parent.parent
MODELS=[GENERAL/'ratio2'/f for f in ('classes.gp','pair.gp','shared45.gp','outer_fields.gp','matching-descent/global.gp')]
PRIMES=(17,53,59,61,127,367,823,853)
START=(0,655672,1613868,3170616,8404992,9625876,10018860,11043092)
FINAL=(10018860,11043092)
parser=argparse.ArgumentParser()
parser.add_argument('--gp',default='gp')
args=parser.parse_args()
def gp(work,files):
    proc=subprocess.run([args.gp,'-q','-s','750M',*map(str,files)],cwd=work,text=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=True)
    if proc.stderr:raise RuntimeError(proc.stderr)
    return proc.stdout.splitlines()
def matches(lines,tag):
    return [ast.literal_eval(s[len(tag):])for s in lines if s.startswith(tag)]
def write(p,s):p.write_text(s+'\n')
def dyadic():
    cur={(iv,t,k)for iv,t,k in product(range(2),repeat=3)if not iv or t%2==0}
    def defect(z):return 1 if z%2 else (2 if z%4==0 else 3)
    for h in range(1,9):
        q=2**h
        if h>1:cur={(iv,t+a*q//2,k+b*q//2)for iv,t,k in cur for a,b in product(range(2),repeat=2)}
        old=cur;cur=set()
        for iv,t,k in old:
            u,v=(t,1)if iv else (1,t)
            A,B,C=v**5-2*u**5,-5*(v**3-2*u**3),4*(v-2*u)
            if (A*k**4+B*k*k+C)%q==0 and (h==1 or defect(k*v)==defect(k*u)+1):cur.add((iv,t,k))
    return sorted({(iv,t,(2*((1-2*t**5)if iv else(t**5-2))*k*k-5*((1-2*t**3)if iv else(t**3-2)))%q)for iv,t,k in cur})
def center(p):
    F=lambda u:u*(u*u-1)*(u*u-4)%p
    fibers=defaultdict(list)
    for v in range(p):fibers[F(v)].append(v)
    ans={(p,3),(p,p-3),(2,-30%p)}
    for u in range(1,p):
        for v in fibers[2*F(u)%p]:
            t=v*pow(u,-1,p)%p
            ans.add((t,(2*(pow(t,5,p)-2)*u*u-5*(pow(t,3,p)-2))%p))
    return sorted(ans)
class Group:
    def __init__(self,orders,relations):
        self.orders=orders;self.size=1;self.weights=[]
        for n in orders:self.weights.append(self.size);self.size*=n
        self.relations=[self.coords(j)for j in relations]
    def coords(self,j):return [(j//w)%n for w,n in zip(self.weights,self.orders)]
    def encode(self,u):
        u=list(u)
        for i in range(len(u)-1,-1,-1):
            q,u[i]=divmod(u[i],self.orders[i])
            for j in range(i):u[j]+=q*self.relations[i][j]
        return sum(x*w for x,w in zip(u,self.weights))
    def quotient(self,n):
        H={self.encode([n*x for x in self.coords(i)])for i in range(self.size)};rep={}
        for i in range(self.size):
            if i not in rep:
                for h in H:rep[self.encode([a+b for a,b in zip(self.coords(i),self.coords(h))])]=i
        return rep
    def images(self,gs,rep,V):
        c=[self.coords(x)for x in gs]
        return {v:rep[self.encode([sum(r[i]*n for r,n in zip(c,v))for i in range(len(self.orders))])]for v in V}
def parse_rationals(l):return [Fraction(x)for x in re.findall(r'[-]?[0-9]+(?:/[0-9]+)?',l)]
with tempfile.TemporaryDirectory()as raw:
    wd=Path(raw);shutil.copy(ROOT/'even.gp',wd/'even.gp')
    rank=gp(wd,[MODELS[0],ROOT/'local.gp']);r=matches(rank,'LOCAL ');rc=matches(rank,'RANK CONTROL ')
    assert matches(rank,'CONTROL7 ')==[[143]]
    assert len(r)==1 and r[0][1:4]==[[1,1,1,1,2],3,3] and r[0][-1]==[0,3,4,7,8,11,12,15] and rc==[[1,[8]],[2,[12]],[3,[7]]]
    base=json.loads((GENERAL/'ratio2/matching-descent/good_sieve.json').read_text())
    assert sorted(base['surviving']['1'])==list(START)
    disks=dyadic()
    zlist=[list(row)for row in disks];ds=sorted({(i,t,8)for i,t,z in disks})
    write(wd/'bad2_cells.gp','disks2J='+str(zlist)+';')
    tests=[[0,'-1/2',30],[0,'-16/5',30]]+[list(x)for x in ds]
    write(wd/'edge_inputs.gp','edgetests='+str(tests).replace("'","")+';')
    centers={p:center(p)for p in PRIMES}
    query=[[p,sorted({t for t,z in rows})]for p,rows in centers.items()]
    write(wd/'directions.gp','omasks='+str(list(FINAL))+';orbparts='+str(query)+';')
    rows=gp(wd,MODELS+[wd/'edge_inputs.gp',ROOT/'edge2.gp',wd/'directions.gp',ROOT/'good_flags.gp'])
    ee={}
    for l in rows:
        m=re.match(r'EDGE2 \[\[(\d+), ([-]?[0-9]+(?:/[0-9]+)?), (\d+)\], \[(\[[0-9, ]*\]),',l)
        if m:ee[(int(m[1]),Fraction(m[2]),int(m[3]))]=ast.literal_eval(m[4])
    assert ee.pop((0,Fraction(-1,2),30))==[9625876] and ee.pop((0,Fraction(-16,5),30))==[10018860]
    assert set(ee)==set(ds)
    for (i,t,h),v in ee.items():assert v==([] if i else [FINAL[bool(t%8)]])
    ors=matches(rows,'ORBIT ');assert [a[0]for a in ors]==list(PRIMES)
    directions={p:{m:set(ts)for m,ts in al}for p,d,f,al in ors}
    disks_seen=gp(wd,[ROOT/'bad2.gp'])
    sg=parse_rationals(next(s for s in disks_seen if s.startswith('GENERATORS ')))
    gens=[(2*x,y)for x,y in zip(sg[::2],sg[1::2])]
    loc=[parse_rationals(s)for s in disks_seen if s.startswith('DYADIC ')]
    assert {(i,t,z)for i,t,z,x,y in loc}==set(disks) and len(loc)==len(disks)==128
    def norm(x,y):
        v=(y-123*x)/2
        return (int(x)%8,int(v)%8)if x.denominator==v.denominator==1 else None
    V2=list(product(range(1,8,2),range(1,8,2),range(0,8,2),range(8)))
    V3=list(product(range(3),repeat=4))
    dyad={m:{norm(2*x,y)for i,t,z,x,y in loc if m in ee[(i,t,8)]}for m in FINAL}
    rows2={v:norm(*(sum(n*g[j]for n,g in zip(v,gens))for j in range(2)))for v in V2}
    survivors={m:{(v,w)for v in V2 if rows2[v] in dyad[m] for w in V3}for m in FINAL}
    init={m:len(v)for m,v in survivors.items()}
    need={p:[[t,z]for t,z in cs if any(t in ts for ts in directions[p].values())]for p,cs in centers.items()}
    write(wd/'subgroups.gp','extraloc=Map();\n'+'\n'.join(f'mapput(extraloc,{p},{ls});'for p,ls in need.items()))
    sets={}
    for ex,prime,vs in [(8,2,V2),(3,3,V3)]:
        write(wd/'primary.gp',f'jprime={prime};')
        tab=matches(gp(wd,[wd/'primary.gp',wd/'subgroups.gp',ROOT/'good_group.gp']),'JGROUP ')
        assert [a[0]for a in tab]==list(PRIMES)
        for p,n,co,orders,rels,gs,points in tab:
            G=Group(orders,rels);assert G.size*co==n and co%prime
            power=G.size
            while power%prime==0:power//=prime
            assert power==1
            rep=G.quotient(ex);im=G.images(gs,rep,vs);L={(t,z):rep[j]for t,z,j in points};assert set(L)==set(map(tuple,need[p]))
            sets[p,prime]=(im,L,[n,co,orders,rels,gs,points])
    ker=[w for w in V3 if all(sets[p,3][0][w]==0 for p in PRIMES)]
    assert ker==[(0,0,0,0)]
    stages=[]
    for p in PRIMES:
        im2,l2,_=sets[p,2];im3,l3,_=sets[p,3]
        for m in FINAL:
            opts={(j,l3[pt])for pt,j in l2.items() if pt[0] in directions[p][m]}
            survivors[m]={(v,w)for v,w in survivors[m]if(im2[v],im3[w])in opts}
        stages.append([p,[len(survivors[m])for m in FINAL]])
    assert all(not v for v in survivors.values()),stages
    receipt={'good_order_7':143,'rank_local':r,'rank_controls':rc,'initial_matching_masks':START,'dyadic_disks':[[*r,ee[r[0],r[1],8]]for r in disks],'generator_logs':[[str(x)for x in g]for g in gens],'point_logs':[[int(i),int(t),int(z),str(x),str(y)]for i,t,z,x,y in loc],'good_flags':ors,'groups':{p:{q:sets[p,q][2]for q in (2,3)}for p in PRIMES},'mod3_kernel':ker,'initial_tuple_counts':init,'stages':stages}
    print(json.dumps(receipt,separators=(',',':'),sort_keys=True))
