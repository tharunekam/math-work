"""Select unit and conflicting rows with four simultaneous clause-position bitsets."""
import argparse
from pathlib import Path
from hashlib import sha256
import json,time

def literal(x):
    return 2*(abs(x)-1)+int(x>0)

def plan(items):
    x=next(items)
    return (literal(x),plan(items),plan(items)) if x else None

class Columns:
    def __init__(self, fs):
        self.rows=[sum(1<<x for x in row) for row in fs]
        self.inc={};pad=[0]*4
        for i,clause in enumerate(fs):
            for j in range(4):
                if j>=len(clause):
                    pad[j]|=1<<i
                else:
                    self.inc.setdefault(clause[j],[0]*4)[j]|=1<<i
        self.sat={k:a|b|c|d for k,(a,b,c,d) in self.inc.items()}
        self.base=(0,(1<<len(fs))-1,*pad)
        self.units=self.nodes=self.conflicts=self.opposites=self.holds=0
    def assign(self,s,t):
        ex,left,a,b,c,d=s
        if ex>>t&1:
            self.opposites+=1
            return None
        if ex>>(t^1)&1:return s
        f,g,h,k=self.inc.get(t^1,(0,0,0,0))
        return (ex|(1<<(t^1)),left&~self.sat.get(t,0),a|f,b|g,c|h,d|k)
    def propagate(self,state):
        while state is not None:
            ex,act,a,b,c,d=state
            ab=a&b;cd=c&d
            conflict=act&ab&cd
            if conflict:
                i=(conflict&-conflict).bit_length()-1
                assert self.rows[i]&~ex==0
                self.conflicts+=1
                return None
            units=act&((ab&(c|d))|(cd&(a|b)))
            if not units:return state
            i=(units&-units).bit_length()-1
            rest=self.rows[i]&~ex
            assert rest>0 and not (rest&(rest-1))
            self.units+=1
            state=self.assign(state,rest.bit_length()-1)
        return None
    def solve(self,assumptions,tree):
        state=self.base
        for t in assumptions:
            if state is not None:state=self.assign(state,literal(t))
        def walk(s,t):
            if s is None:return True
            s=self.propagate(s)
            if s is None:return True
            if t is None:return False
            i,y,n=t
            self.nodes+=1
            return walk(self.assign(s,i),y) and walk(self.assign(s,i^1),n)
        return walk(state,tree)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for arg in ['cnf','filters','assumptions','trees','output']:p.add_argument(arg,type=Path)
    p.add_argument('--only',type=int)
    a=p.parse_args();src=[a.cnf,a.filters,a.assumptions,a.trees]
    clauses=[[literal(k) for k in map(int,s.split()[:-1])] for s in a.cnf.read_text().splitlines() if s and s[0] not in 'pc']
    data=[q.read_text().splitlines() for q in src[1:]]
    logs=[];begin=time.monotonic()
    for i,(fl,ass,tree) in enumerate(zip(*data,strict=True)):
        if a.only is not None and i!=a.only:continue
        l,r,*xs=ass.split();u,v,_,_,*ts=tree.split();assert (l,r)==(u,v)
        db=[clauses[j] for j in map(int,fl.split())];assert all(len(row)<=4 and len(set(row))==len(row) for row in db)
        solver=Columns(db);it=iter(map(int,ts));pt=plan(it);assert next(it,None) is None
        if not solver.solve(tuple(map(int,xs)),pt):raise RuntimeError(f'unclosed pair {i} {l} {r}')
        logs.append((i,len(db),solver.nodes,solver.units,solver.conflicts,solver.opposites))
    a.output.write_text(json.dumps(dict(scope='Independent four-lane clause-column unit selection; every selected unit or contradictory row is replayed against the real literal mask. Not a Lean kernel verdict.',input_sha256={q.name:sha256(q.read_bytes()).hexdigest() for q in src},pairs=len(logs),seconds=round(time.monotonic()-begin,3),totals={k:sum(x[j] for x in logs) for j,k in enumerate(['case','clauses','split_nodes','proved_units','clause_conflicts','contradictory_choices']) if j},largest_actual_case=max(logs,key=lambda t:t[3])),indent=2)+'\n')
    print(a.output.read_text())
if __name__=='__main__':main()
