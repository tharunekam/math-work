"""Arithmetic-code the DFS reason choices with a separate adaptive model per signed literal."""
from collections import defaultdict
from pathlib import Path
import gzip,hashlib,json,sys
def trace(packet):
    rows=[set(c) for c in packet['inputs']]
    sig=hashlib.sha256()
    all_events=[]
    for idx,chain in enumerate(packet['chains'],len(rows)):
        res=rows[chain[0]].copy()
        reason={}
        for j in chain[1:]:
            opponent,=[lit for lit in res if lit^1 in rows[j]]
            assert opponent not in reason
            reason[opponent]=j
            res.remove(opponent);res.update(rows[j]-{opponent^1})
        events=[]
        # Each literal is either false by an assumption or the complement of a propagated unit.
        agenda=list(reversed(sorted(rows[chain[0]])))
        visited=set(); terminals=set()
        while agenda:
            lit=agenda.pop()
            if lit in visited:continue
            visited.add(lit)
            j=reason.get(lit,-1)
            events.append((lit,j))
            if j<0:terminals.add(lit)
            else:agenda.extend(reversed(sorted(rows[j]-{lit^1})))
        assert terminals==res and len(visited)==len(reason)+len(terminals)
        assert terminals <= set(k for k,j in events if j<0)
        rows.append(res)
        sig.update((' '.join(map(str,sorted(res)))+'\n').encode())
        all_events.append((chain[0],events))
    assert not rows[-1]
    print('rows',len(all_events),'events',sum(len(e) for _,e in all_events),'digest',sig.hexdigest(),flush=True)
    return rows,all_events



FULL=1<<32
HALF=FULL>>1
QUARTER=HALF>>1

class Encoder:
    def __init__(self):
        self.lo=0;self.hi=FULL-1;self.pending=0;self.data=bytearray();self.bits=0
    def bit(self,value):
        if self.bits%8==0:self.data.append(0)
        self.data[-1]|=value<<(7-(self.bits%8));self.bits+=1
    def carry(self,value):
        self.bit(value)
        for _ in range(self.pending):self.bit(value^1)
        self.pending=0
    def add(self,a,b,total):
        assert 0<=a<b<=total
        length=self.hi-self.lo+1
        self.hi=self.lo+length*b//total-1
        self.lo+=length*a//total
        while True:
            if self.hi<HALF:self.carry(0)
            elif self.lo>=HALF:
                self.carry(1);self.lo-=HALF;self.hi-=HALF
            elif self.lo>=QUARTER and self.hi<3*QUARTER:
                self.pending+=1;self.lo-=QUARTER;self.hi-=QUARTER
            else:break
            self.lo*=2;self.hi=self.hi*2+1
    def finish(self):
        self.pending+=1;self.carry(int(self.lo>=QUARTER))
        return bytes(self.data)

def encode(packet,target):
    rows,ev=trace(packet);n=len(packet['inputs'])
    hist=defaultdict(dict);total=defaultdict(int);occ=defaultdict(list);where={}
    def add_row(i):
        for val in rows[i]:
            k=val^1;where[k,i]=len(occ[k]);occ[k].append(i)
    for i in range(n):add_row(i)
    e=Encoder()
    for i,(head,steps) in enumerate(ev,n):
        e.add(head,head+1,i)
        for lit,j in steps:
            cache=hist[lit];ss=total[lit];esc=max(1,len(cache));full=ss+esc
            if j in cache:
                lo=0
                for k,ct in cache.items():
                    if k==j:break
                    lo+=ct
                e.add(lo,lo+cache[j],full)
            else:
                e.add(ss,full,full)
                k=0 if j<0 else 1+where[lit,j]
                e.add(k,k+1,1+len(occ[lit]))
            cache[j]=cache.get(j,0)+1;total[lit]+=1
        add_row(i)
    target.write_bytes(e.finish())
    print('encoded bits',e.bits,'bytes',target.stat().st_size,'sha256',hashlib.sha256(target.read_bytes()).hexdigest())
if __name__=='__main__': encode(json.load(gzip.open(sys.argv[1],'rt')),Path(sys.argv[2]))
