"""Construct rank-six regions using disjoint compulsory planes and rank submodularity."""
from collections import defaultdict, deque
from itertools import combinations
from pathlib import Path
import json
from classify_cyclic import planes

here=Path(__file__).resolve().parent
REC=json.loads((here/'regular-cyclic-32-certificates.json').read_bytes())
def points(x):
    out=[]
    while x:
        low=x&-x;out.append(low.bit_length()-1);x-=low
    return out
def mask(xs):return sum(1<<x for x in xs)
class Search:
    def __init__(self, bases):
        self.B=[mask(b) for b in planes(bases)]
        self.cid={};self.nodes=[]
        self.pairs=defaultdict(list)
        for i,b in enumerate(self.B):
            for p in combinations(points(b),2):self.pairs[mask(p)].append(i)
        self.q4={}
        for p,b in self.pairs.items():
            for q,c in self.pairs.items():
                if not p&q and b!=c:self.q4[p|q]=(b[0],p,c[0],q)
        self.owner={};self.wait=deque();self.used={}
    def close(self,x):
        steps=[]
        while True:
            old=x
            for i,b in enumerate(self.B):
                missing=b&~x
                if missing.bit_count()==1:
                    x|=missing;steps.append((i,missing.bit_length()-1))
            if x==old:return x,steps
    def add(self,r,kind,details,x):
        y,steps=self.close(x)
        k=(r,y)
        if k not in self.cid:
            self.cid[k]=len(self.nodes);self.nodes.append((r,kind,details,steps,y))
            if r==6:self.wait.append(self.cid[k])
        return self.cid[k]
    def seed(self,r,x):return self.add(r,'seed',points(x),x)
    def prep5(self):
        ret={}
        for b in self.B:
            basis=points(b)[:3];outside=points(((1<<32)-1)^b)
            for x,y in combinations(outside,2):
                i=self.seed(5,mask(basis+[x,y]))
                ret[self.nodes[i][-1]]=i
        return ret
    def add6(self):
        import numpy as np
        seeds=np.array([1|mask(t) for t in combinations(range(1,32),5)],dtype=np.uint32)
        vals=seeds.copy()
        while True:
            prev=vals.copy()
            for b in self.B:
                rem=np.uint32(b) & ~vals
                vals |= np.where(((rem-1)&rem)==0,rem,np.uint32(0))
            if np.array_equal(vals,prev):break
        count=np.zeros(len(vals),np.uint8)
        for b in self.B:count+=((vals&np.uint32(b))==b)
        seen=set()
        for n in np.flatnonzero(count>=2):
            x,s=int(vals[n]),int(seeds[n])
            if x in seen:continue
            bs=[b for b in self.B if x&b==b]
            if not any(not(a&b) for a,b in combinations(bs,2)):continue
            for t in range(32):
                y=self.rot(x,t)
                if y not in seen:self.seed(6,self.rot(s,t));seen.add(y)
    @staticmethod
    def rot(x,t):return ((x<<t)|(x>>(32-t)))&0xffffffff
    def join5(self,R5):
        by4=defaultdict(list);by5=defaultdict(list)
        for y,j in R5.items():
            pp=points(y)
            for K in combinations(pp,4):
                k=mask(K)
                if k in self.q4:by4[k].append(y)
            for K in combinations(pp,5):by5[mask(K)].append(y)
        for x,i in R5.items():
            if x!=min(self.rot(x,u) for u in range(32)):continue
            pp=points(x);seen=set()
            for size,dct in ((4,by4),(5,by5)):
                for K in combinations(pp,size):
                    k=mask(K)
                    for y in dct[k]:
                        if y in seen:continue
                        seen.add(y)
                        if min((x&~y).bit_count(),(y&~x).bit_count())<2:continue
                        joined,_=self.close(x|y)
                        if (6,joined) in self.cid:continue
                        bb=[b for b in self.B if (b&joined)==b]
                        if not any(not(b&c) for b,c in combinations(bb,2)):continue
                        for t in range(32):
                            xx,yy,kk=(self.rot(v,t) for v in (x,y,k))
                            if size==4:
                                details=[R5[xx],R5[yy],*self.q4[kk]]
                                kind='glue5-pair-lines'
                            else:
                                details=[R5[xx],R5[yy],kk]
                                kind='glue5-five-points'
                            self.add(6,kind,details,xx|yy)
    def traverse(self):
        while self.wait:
            i=self.wait.popleft();x=self.nodes[i][-1]
            present=[a for a,b in enumerate(self.B) if b&x==b]
            if len(present)>=18:return i
            for a,c in combinations(present,2):
                if self.B[a]&self.B[c]:continue
                key=a,c
                if key not in self.owner:
                    self.owner[key]=i;continue
                j=self.owner[key];y=self.nodes[j][-1]
                if x&~y==0:continue
                if y&~x==0:
                    self.owner[key]=i;continue
                v=self.add(6,'equal6-disjoint-blocks',[i,j,a,c],x|y)
                self.owner[key]=v
        return None
    def export(self,i):
        deps={}
        def visit(i):
            if i in deps:return
            r,k,d,st,x=self.nodes[i]
            if k!='seed':
                for j in d[:2]:visit(j)
            deps[i]=len(deps)
        visit(i)
        out=[]
        for j in deps:
            r,k,d,s,x=self.nodes[j]
            if k!='seed':d=[deps[d[0]],deps[d[1]],*d[2:]]
            out.append({'upper_rank':r,'rule':k,'premises':d,'closure_steps':s,'known':points(x)})
        return {'nodes':out,'full_blocks':[k for k,b in enumerate(self.B) if b&self.nodes[i][-1]==b]}
if __name__=='__main__':
    for row in sorted(REC['classes'], key=lambda r:(r['id'] not in (4,11),r['id'])):
        if row['six_seed_max_blocks']>=18:continue
        f=here/f'rank-classes/class-{row["id"]:02d}.json'
        f.parent.mkdir(exist_ok=True)
        if f.exists():continue
        s=Search(row['full_bases'])
        s.add6()
        i=s.traverse()
        if i is None:
            r5=s.prep5()
            print('class',row['id'],'adding rank5 unions',len(r5),len(s.nodes),flush=True)
            s.join5(r5);i=s.traverse()
        if i is None:
            print('unresolved',row['id'],flush=True);continue
        proof=s.export(i)
        obj={'class':row['id'],'bases':row['full_bases'],**proof}
        f.write_text(json.dumps(obj,separators=(',',':'))+'\n')
        print('class',row['id'],'proved',len(proof['full_blocks']),'blocks',len(proof['nodes']),'nodes',flush=True)
