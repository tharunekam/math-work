"""Derive binary implications by unit propagation under one literal assumption.

Each generated clause has a short explicit RUP certificate in the original
geometric formula and earlier implications. No new propositional variable is used.
"""
import argparse
from collections import deque
from pathlib import Path


class Watched:
    def __init__(self,clauses,n):
        self.n=n
        self.rows=[list(c) for c in clauses]
        self.by=[[] for _ in range(2*n+1)]
        self.units=[]
        for i,c in enumerate(self.rows,1):
            if len(c)==1:
                self.units.append((c[0],i))
            else:
                self.by[c[0]].append(i)
                self.by[c[1]].append(i)

    def probe(self,units):
        true={}
        trail=[]
        q=deque(units)
        while q:
            s,why=q.popleft()
            if s in true:
                continue
            if -s in true:
                return trail,why
            true[s]=why
            trail.append((s,why))
            watch=self.by[-s]
            j=0
            while j<len(watch):
                ident=watch[j]
                c=self.rows[ident-1]
                if c[0]==-s: c[0],c[1]=c[1],c[0]
                head=c[0]
                if head in true:
                    j+=1;continue
                new=next((k for k in range(2,len(c)) if -c[k] not in true), None)
                if new is not None:
                    c[1],c[new]=c[new],c[1]
                    watch[j]=watch[-1];watch.pop()
                    self.by[c[1]].append(ident)
                elif -head in true:
                    return trail,ident
                else:
                    q.append((head,ident));j+=1
        return trail,None


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('input',type=Path);p.add_argument('output',type=Path)
    p.add_argument('--max-binaries',type=int,default=200000)
    args=p.parse_args()
    rows=[];n=0
    for line in args.input.read_text().splitlines():
        t=line.split()
        if not t or t[0]=='c':continue
        if t[0]=='p': n=int(t[2]);continue
        vals=list(map(int,t)); assert vals[-1]==0
        rows.append(tuple(vals[:-1]))
    m=len(rows);watch=Watched(rows,n)
    deriv=[];known={tuple(sorted(c)): i+1 for i,c in enumerate(rows)}
    global_unit={}
    def add(c,hints):
        key=tuple(sorted(c))
        if key in known:return known[key]
        assert hints
        row_id=len(rows)+1
        # Replay the new clause before it may become an antecedent of any other.
        false=set(c)
        for j in hints:
            avail=[x for x in rows[j-1] if x not in false]
            if not avail:break
            assert len(avail)==1,(row_id,j,avail,c)
            false.add(-avail[0])
        else: raise ValueError('failed RUP implication')
        rows.append(tuple(c));deriv.append((row_id,c,hints));known[key]=row_id
        return row_id
    for s,j in watch.units:global_unit[s]=j
    baseline,conflict=watch.probe(watch.units)
    assert conflict is None
    for s,j in baseline:
        if s not in global_unit:
            refs=[global_unit[-x] for x in rows[j-1] if x!=s]
            global_unit[s]=add((s,),refs+[j])
    print('base units',len(global_unit),flush=True)
    # Each run starts from the entire independently justified unit closure.
    probes=0
    for var in range(1,n+1):
        for s in (var,-var):
            if s in global_unit or -s in global_unit:continue
            trail,conflict=watch.probe(list(global_unit.items())+[(s,0)])
            conditional={}
            for x,j in trail:
                if x in global_unit or x==s:continue
                refs=[]
                for v in rows[j-1]:
                    if v!=x and v!=-s:
                        refs.append(global_unit[-v] if -v in global_unit else conditional[-v])
                conditional[x]=add((-s,x),refs+[j])
            if conflict:
                c=rows[conflict-1]
                refs=[global_unit[-v] if -v in global_unit else conditional[-v] for v in c if v!=-s]
                global_unit[-s]=add((-s,),refs+[conflict])
            probes+=1
            if len(deriv)>args.max_binaries:break
        if len(deriv)>args.max_binaries:break
    args.output.mkdir(exist_ok=True,parents=True)
    with (args.output/'augmented.cnf').open('w') as fp:
        print('p cnf',n,len(rows),file=fp)
        for c in rows:print(*c,0,file=fp)
    with (args.output/'implications.lrat').open('w') as fp:
        for j,c,h in deriv:print(j,*c,0,*h,0,file=fp)
    print('originals',m,'new',len(deriv),'units',len(global_unit),'probes',probes,flush=True)

if __name__=='__main__':main()
