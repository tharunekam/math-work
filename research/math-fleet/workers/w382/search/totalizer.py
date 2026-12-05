"""Compare balanced cardinality encodings for the exact width-45 catalogue."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import tempfile

class Balanced:
    def __init__(self,n,catalogue,k,both,order,cut=False):
        self.n=n;self.top=n;self.tags=[('point',i) for i in range(n)];self.rows=[]
        for d in range(1,(n-1)//3+1):
            for a in range(n-3*d):
                self.add(('progression',a,d),[-(1+a+j*d) for j in range(4)])
        sequence=(list(range(n)) if order=='natural' else list(range(0,n,2))+list(range(1,n,2)))
        def node(xs):
            if len(xs)==1:return [True,xs[0]+1]
            middle=len(xs)//2
            left=node(xs[:middle]);right=node(xs[middle:])
            # Capped nodes are used only on a single arithmetic progression of positions.
            # Its free cardinality is bounded by the matching finite interval result.
            arithmetic=all(xs[j]-xs[j-1]==xs[1]-xs[0] for j in range(2,len(xs)))
            bounds={5:4,6:5,11:8,12:8,22:13,23:14}
            cap=bounds.get(len(xs),len(xs)) if cut and arithmetic else len(xs)
            size=min(k,cap,len(left)+len(right)-2)
            z=[True]
            for t in range(1,size+1):
                self.top+=1;self.tags.append(('threshold',tuple(xs),t));z.append(self.top)
                for a in range(max(0,t-1-(len(right)-1)),min(t-1,len(left)-1)+1):
                    b=t-1-a
                    self.add(('split',tuple(xs),t,a,b),[-z[t],left[a+1] if a+1<len(left) else False,
                                                      right[b+1] if b+1<len(right) else False])
                if both:
                    for a in range(max(0,t-(len(right)-1)),min(t,len(left)-1)+1):
                        b=t-a
                        self.add(('merge',tuple(xs),t,a,b),[self.neg(left[a]),self.neg(right[b]),z[t]])
            return z
        self.add(('target',),[node(sequence)[k]])
        for m in catalogue:self.add(('excluded',m),[-(i+1) for i in range(n) if (m>>i)&1])
    def neg(self,x):return not x if type(x) is bool else -x
    def add(self,kind,lits):
        if any(x is True for x in lits):return
        self.rows.append((kind,tuple(x for x in lits if x is not False)))
    def dimacs(self):
        return (f'p cnf {self.top} {len(self.rows)}\n'+''.join(' '.join(map(str,row))+' 0\n' for _,row in self.rows)).encode()


def measure(n,k,masks,both,order,solver,checker,cnf,report,cut=False):
    f=Balanced(n,masks,k,both,order,cut);data=f.dimacs();cnf.write_bytes(data)
    fd=os.memfd_create("totalizer-catalogue",flags=0)
    try:
        proof=Path(f'/proc/self/fd/{fd}')
        args=[solver,"--plain","--lrat","--no-binary","-q",cnf,proof]
        result=subprocess.run(args,pass_fds=[fd],capture_output=True,timeout=900)
        assert result.returncode==20 and b's UNSATISFIABLE' in result.stdout
        checked=subprocess.run([checker,cnf,proof],pass_fds=[fd],capture_output=True,timeout=600)
        assert checked.returncode==0 and b'VERIFIED' in checked.stdout
        digest=sha256();learned=hints=0
        with proof.open('rb') as stream:
            for line in stream:
                digest.update(line);bits=line.split()
                if not bits or bits[1]==b'd':continue
                end=bits.index(b'0',1);assert all(int(x)>0 for x in bits[end+1:-1])
                learned+=1;hints+=len(bits)-end-2
        meta=dict(n=n,k=k,order=order,bidirectional=both,clipped_arithmetic_counters=cut,variables=f.top,clauses=len(f.rows),supports=len(masks),
                  formula_sha256=sha256(data).hexdigest(),proof_sha256=digest.hexdigest(),raw_bytes=os.fstat(fd).st_size,
                  additions=learned,positive_hints=hints,solver_exit=result.returncode,checker_exit=checked.returncode,
                  checker_stdout=checked.stdout.decode(),lean_verified=False)
        report.write_text(json.dumps(meta,indent=2)+'\n')
        print(json.dumps(meta),flush=True)
    finally:os.close(fd)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--cut',action='store_true');p.add_argument('mode',choices=['one','both']);p.add_argument('order',choices=['natural','parity'])
    for field in ('masks','solver','checker','cnf','report'):p.add_argument(field,type=Path)
    a=p.parse_args();measure(45,23,list(map(int,a.masks.read_text().split())),a.mode=='both',a.order,a.solver.resolve(),a.checker.resolve(),a.cnf.resolve(),a.report.resolve(),a.cut)
