"""Independently recover clauses and LRAT from the packed initial subset and adaptive reason stream."""
from collections import defaultdict
from pathlib import Path
from hashlib import sha256
import json,subprocess,sys,tempfile

TOP=1<<32
MID=TOP//2
QTR=TOP//4

class Reader:
    def __init__(self,bits):
        self.data=bits;self.pos=0;self.a=0;self.b=TOP-1;self.x=0
        for _ in range(32):self.x=self.x*2+self.bit()
    def bit(self):
        k=self.pos;self.pos+=1
        return (self.data[k//8]>>(7-k%8))&1 if k<8*len(self.data) else 0
    def symbol(self,scale):
        return ((self.x-self.a+1)*scale-1)//(self.b-self.a+1)
    def advance(self,low,high,scale):
        if not 0<=low<high<=scale:raise ValueError('invalid cumulative interval')
        width=self.b+1-self.a
        self.b=self.a+(width*high)//scale-1
        self.a+=(width*low)//scale
        assert self.a<=self.x<=self.b
        while True:
            if self.b<MID:d=0
            elif self.a>=MID:d=MID
            elif self.a>=QTR and self.b<3*QTR:d=QTR
            else:break
            self.a=2*(self.a-d);self.b=2*(self.b-d)+1
            self.x=2*(self.x-d)+self.bit()
    def uniform(self,n):
        val=self.symbol(n);self.advance(val,val+1,n);return val

def audit(bits,initial,cnf,checker,receipt,learned=11470):
    s=Reader(bits.read_bytes());mask=int.from_bytes(initial.read_bytes(),'little')
    geom=cnf.read_text().splitlines();assert geom[0]=='p cnf 1040 35751'
    rows=[];external=[];occ=defaultdict(list)
    def register(lits,id_):
        idx=len(rows);clause=sorted(lits)
        assert len(clause)==len(set(clause)) and all(v^1 not in clause for v in clause)
        rows.append(clause);external.append(id_)
        for lit in clause:occ[lit^1].append(idx)
    for i,line in enumerate(geom[1:]):
        if mask>>i&1:
            register((2*(abs(n)-1)+(n>0) for n in map(int,line.split()[:-1])),i+1)
    assert len(rows)==9540
    start=len(rows);stats=defaultdict(int);total=defaultdict(int);hist=defaultdict(dict)
    def reason(lit):
        counts=hist[lit];seen=total[lit];scale=seen+max(1,len(counts))
        v=s.symbol(scale)
        if v>=seen:
            s.advance(seen,scale,scale)
            u=s.uniform(len(occ[lit])+1)
            par=occ[lit][u-1] if u else -1
            assert par not in counts
        else:
            low=0
            for par,n in counts.items():
                if low+n>v:
                    s.advance(low,low+n,scale);break
                low+=n
            else:raise ValueError('no applicable symbol')
        counts[par]=counts.get(par,0)+1;total[lit]+=1
        return par
    dense=sorted({v//2 for row in rows for v in row});ranks={v:i for i,v in enumerate(dense)}
    digest=sha256()
    with tempfile.TemporaryDirectory(dir=receipt.parent) as temp:
        cert=Path(temp)/'dfs.lrat'
        with cert.open('w') as out:
            for step in range(learned):
                root=s.uniform(len(rows));agenda=[(False,v,-1) for v in reversed(rows[root])]
                marked={};goal=set();pars=[]
                while agenda:
                    end,v,j=agenda.pop()
                    if end:
                        assert marked[v]==1
                        marked[v]=2;pars.append(external[j]);continue
                    if v in marked:
                        if marked[v]==1:raise ValueError(('reason cycle',step,v))
                        continue
                    parent=reason(v);stats['visited_signed_literals']+=1
                    if parent<0:
                        marked[v]=2;goal.add(v);continue
                    assert v^1 in rows[parent]
                    marked[v]=1
                    agenda.append((True,v,parent))
                    agenda.extend((False,w,-1) for w in reversed(rows[parent]) if w!=v^1)
                assert len(pars)==len(set(pars))
                stats['reason_parents']+=len(pars)
                lrat_id=35752+step
                signed=[(v//2+1)*(1 if v%2 else -1) for v in sorted(goal)]
                pars.append(external[root]);print(lrat_id,*signed,0,*pars,0,file=out)
                register(goal,lrat_id)
                digest.update((' '.join(str(2*ranks[v//2]+v%2) for v in sorted(goal))+'\n').encode())
            assert not rows[-1]
        p=subprocess.run([str(checker.resolve()),str(cnf.resolve()),str(cert.resolve())],check=True,capture_output=True,text=True)
        assert 'VERIFIED' in p.stdout
        hashes={path.name:sha256(path.read_bytes()).hexdigest() for path in [bits,initial,cnf,cert]}
        result={'bytes':bits.stat().st_size,'initial_subset_bytes':initial.stat().st_size,'inputs':start,'learned':learned,**stats,
                'decoded_clause_sha256':digest.hexdigest(),'source_hashes':hashes,'c_checker_exit':p.returncode,'c_checker_stdout':p.stdout,'lean_checked':False}
        receipt.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result))
if __name__=='__main__':audit(*(Path(f) for f in sys.argv[1:]))
