from pathlib import Path
from collections import defaultdict
import argparse,itertools,json,subprocess,tempfile
class Solver:
    def __init__(self):self.cl=[];self.n=0
    def var(self):self.n+=1;return self.n
    def exactly1(self, choices):
        self.cl.append(choices)
        prev=None
        for x in choices[:-1]:
            a=self.var();self.cl.append([-x,a])
            if prev:self.cl += [[-prev,a],[-prev,-x]]
            prev=a
        if prev:self.cl.append([-prev,-choices[-1]])
    def solve(self,seconds):
        with tempfile.TemporaryDirectory() as tmp:
            f=Path(tmp)/'f.cnf'
            f.write_text(f'p cnf {self.n} {len(self.cl)}\n'+''.join(' '.join(map(str,cl))+' 0\n' for cl in self.cl))
            try:r=subprocess.run(['/workspace/scratch/993f2fea07fd/lean-env/lean-4.33.1-linux/bin/cadical','-q',str(f)],capture_output=True,timeout=seconds)
            except subprocess.TimeoutExpired:return None
            if r.returncode==20:return False
            assert r.returncode==10,r.stderr
            return {int(x) for l in r.stdout.splitlines() if l.startswith(b'v ') for x in l.split()[1:] if int(x)>0}
def stage(n,S):
    grp=defaultdict(list)
    for b in range(2,n+1):
        for a in range(1,b):grp[b*b-a*a].append((a,b))
    tiles={};old=defaultdict(list);cross=defaultdict(list);meet=defaultdict(list)
    for d in range(n+2,2*n+1):
        for c in range(n+1,d):
            for a,b in grp.get(d*d-c*c,[]):
                v=S.var();tiles[v]=(a,b,c,d);old[a,b].append(v);cross[a,c].append(v);cross[b,d].append(v)
                for label in (a,b,c,d):meet[label].append(v)
    for x in range(1,2*n+1):S.exactly1(meet[x])
    return tiles,old,cross
def search(n,steps,time):
    S=Solver();last=None;tiles=[]
    for j in range(steps):
        t,old,cross=stage(n*2**j,S);tiles.append(t)
        if last is not None:
            for pair,vs in old.items():
                for v in vs:S.cl.append([-v,*last.get(pair,[])])
        last=cross
    picked=S.solve(time);res={'n':n,'steps':steps,'max_seconds':time,'vars':S.n,'clauses':len(S.cl),'status':'UNKNOWN' if picked is None else 'UNSAT' if picked is False else 'SAT'}
    if picked:
        res['stages']=[[entries[v] for v in sorted(picked&entries.keys())] for entries in tiles]
        previous=None
        for j,Q in enumerate(res['stages']):
            w=n*2**j
            assert sorted(x for v in Q for x in v)==list(range(1,2*w+1))
            assert all(1<=a<b<=w<c<d<=2*w and b*b-a*a==d*d-c*c for a,b,c,d in Q)
            if previous is not None: assert previous=={(a,b) for a,b,c,d in Q}
            previous={(a,c) for a,b,c,d in Q}|{(b,d) for a,b,c,d in Q}
    return res
if __name__=='__main__':
    pa=argparse.ArgumentParser();pa.add_argument('n',type=int);pa.add_argument('steps',type=int);pa.add_argument('time',type=int);args=pa.parse_args()
    res=search(args.n,args.steps,args.time);p=Path(__file__).with_name(f'doubling-{args.n}-{args.steps}.json');p.write_text(json.dumps(res)+'\n');print({k:v for k,v in res.items() if k!='stages'})
