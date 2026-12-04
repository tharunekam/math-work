#!/usr/bin/env python3
"""Check every positive LRAT hint against the original numbered corner catalog CNF."""
import hashlib,json,tarfile
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
def need(ok,message):
    if not ok: raise ValueError(message)
def check():
    with tarfile.open(ROOT/'c3333-catalog-review/certificate-bundle.tar.gz','r:gz') as t:
        def read(name,sha,n):
            m=t.getmember(name);need(m.isfile() and m.size==n,name)
            d=t.extractfile(m).read();need(hashlib.sha256(d).hexdigest()==sha,name+' SHA256')
            return d
        s1='7d5c1d906c5c7a182821534c47fc328ffa2ba27d4eaa4f2d187df9b41cf47839'
        s2='cf02ae24978ef32d7808d20ee6757ee9ac489f734fa608b233b90973a06a2cce'
        cnf=read('catalog-proof.cnf',s1,722828);proof=read('catalog-proof.lrat',s2,9135355)
    lines=cnf.splitlines();need(lines[0]==b'p cnf 2308 56519' and len(lines)==56520,'CNF header')
    db={};last=56519
    for i,line in enumerate(lines[1:],1):
        r=tuple(map(int,line.split()));need(r[-1]==0 and all(0<abs(v)<=2308 for v in r[:-1]),'input row')
        db[i]=r[:-1]
    add=deletions=hints=propagations=0;empty=[]
    for line in proof.splitlines():
        t=line.split()
        if not t or t[0]==b'c': continue
        if t[1]==b'd':
            need(int(t[0])>=0 and t[-1]==b'0','deletion')
            for x in map(int,t[2:-1]):
                need(x>0 and x in db,'missing deletion');del db[x];deletions+=1
            continue
        row=list(map(int,t));i=row[0];end=row.index(0,1);need(i>last and row[-1]==0,'addition numbering');last=i
        new=tuple(row[1:end]);hs=row[end+1:-1];need(hs,'missing hints')
        # Falsify the proposed clause. Every unit propagation below preserves forced truth.
        a={}
        for v in new:
            need(0<abs(v)<=2308 and a.get(abs(v),v<0)==(v<0),'invalid proposed clause')
            a[abs(v)]=v<0
        for k,h in enumerate(hs):
            need(h>0 and h in db,'positive live hint required');hints+=1
            unit=None
            for v in db[h]:
                val=a.get(abs(v))
                if val is None:
                    need(unit is None,'nonunit hint');unit=v
                else:need(val!=(v>0),'satisfied hint')
            if unit is None:
                need(k==len(hs)-1,'conflict precedes last hint')
            else:
                need(k<len(hs)-1,'last hint is not a conflict');a[abs(unit)]=unit>0;propagations+=1
        db[i]=new;add+=1
        if not new: empty.append(i)
    need(add==19836 and empty,'empty clause not established')
    return dict(kind='original_numbered_CNF_positive_LRAT_replay',input_sha256=s1,lrat_sha256=s2,
        input_clauses=56519,variables=2308,derived_clauses=add,checked_positive_hints=hints,
        unit_propagations=propagations,deleted_clause_ids=deletions,empty_clause_ids=empty,
        refutation_checked=True,Lean_kernel_checked=False,official_checked=False,publication_ready=False)
if __name__=='__main__':print(json.dumps(check(),indent=2))
