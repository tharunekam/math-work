"""Complete the remaining head-bits-11 case with two certified prefix exceptions."""
from pathlib import Path
from collections import Counter
import argparse, gzip, hashlib, json, os, sys, time
from endpoint_cubes import HERE, Solver, POSITIONS, verify

PREFIX=[set(x['prefix']) for x in json.loads((HERE/'exception46.json').read_text())]
MASKS=[sum(1<<i for i in p) for p in PREFIX]

class ClassificationSolver(Solver):
    def visit(self,yes,no):
        for j,mask in enumerate(MASKS):
            if yes&mask==mask:return ('e',j)
        try:return super().visit(yes,no)
        except ValueError as ex:
            if ex.args!=('integral counterexample',):raise
        # The integer vector identifies a potentially feasible exception. Its use
        # only selects a split. The two branches still exhaust the Boolean bit.
        model=self.solver.getSolution().col_value
        witness=sum(1<<i for i,v in enumerate(model) if v>.5)
        choices=[m for m in MASKS if witness&m==m]
        if not choices:raise ValueError(('uncovered integral pattern',witness))
        remaining=choices[0]&~yes
        assert remaining and not remaining&no
        i=remaining.bit_length()-1;base=self.solver.getBasis()
        on=self.branch(i,1,yes,no,base);off=self.branch(i,0,yes,no,base)
        return ('s',i,on,off)

def main():
    arg=argparse.ArgumentParser();arg.add_argument('--dir',type=Path,default=HERE/'cubes')
    arg.add_argument('--first',type=int,default=64);arg.add_argument('--last',type=int,default=96)
    arg.add_argument('--join',action='store_true');args=arg.parse_args();args.dir.mkdir(exist_ok=True)
    totals=Counter();index={}
    for num in range(args.first,args.last):
        k=num%32
        fixed=([(0,0)] if num<32 else [(0,1),(1,0)] if num<64 else [(0,1),(1,1)])
        fixed.extend((i,k>>j&1) for j,i in enumerate(POSITIONS))
        yes=sum(1<<i for i,v in fixed if v);no=sum(1<<i for i,v in fixed if not v)
        file=args.dir/f'cube-{num:02d}.json.gz'
        if file.exists():
            obj=json.loads(gzip.decompress(file.read_bytes()));assert [list(x) for x in fixed]==obj['fixed']
        elif args.join:raise RuntimeError(f'missing cube {num}')
        else:
            assert num>=64
            solver=ClassificationSolver(45,23,'verified32',200000)
            for i,v in fixed:solver.solver.changeColBounds(i,v,v)
            start=time.monotonic();tree=solver.visit(yes,no)
            obj={'cube':num,'fixed':fixed,'nodes':solver.stats['nodes'],'elapsed':round(time.monotonic()-start,3),'tree':tree}
            tmp=file.with_suffix('.tmp');tmp.write_bytes(gzip.compress(json.dumps(obj,separators=(',',':')).encode(),mtime=0));tmp.replace(file)
        stats=verify(obj['tree'],yes,no,MASKS);totals.update(stats)
        index[num]=dict(stats,sha256=hashlib.sha256(file.read_bytes()).hexdigest())
        print(num,obj['nodes'],obj['elapsed'],dict(stats),flush=True)
    if args.first==0 and args.last==96:
        (args.dir/'classification.json').write_text(json.dumps({'interval':45,'ordinary_cap':23,'alternative_prefixes':list(map(sorted,PREFIX)),
          'positions':POSITIONS,'certificate':'All cases replayed with integer arithmetic. Lean kernel replay is separate.',
          'completed':96,'stats':totals,'hashes':index},indent=2)+'\n')
if __name__=='__main__':main()
