"""Search the fixed 5 case. The target and all inherited sources are pinned in the receipt."""
from pathlib import Path
import argparse,hashlib,json,sys,time
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE/'search_acceleration'))
sys.path.insert(0,str(HERE/'generator'))
from five_strong_window import WindowModel
from durable_sharp_v9_residue import Model
ARITH=(HERE/'generator/SevenArith.snapshot.lean').read_text()

def model(cls):
    return cls('five', ARITH, 2**21, 7, 16, 8, False, True,
               mersenne_odd_tail=True, mersenne_window=False, residue_modulus=0)
def run():
    opt=argparse.ArgumentParser()
    opt.add_argument('--prefix',nargs='*',type=int,default=[])
    opt.add_argument('--check',type=int,default=0)
    opt.add_argument('--output',default='fixed17')
    opt.add_argument('--max',type=int,default=0)
    args=opt.parse_args()
    fast=model(WindowModel); slow=model(Model)
    count=0; leaves=0; verify=0; maximum=0; r=hashlib.sha256(); start=time.monotonic()
    frontier=[([5,23,137,547],3)]
    justroot=True
    with open(args.output+'.cuts','wb') as f:
      while frontier and (not args.max or count<args.max):
        X,N=frontier.pop()
        prefix=[x for x in reversed(X[:-4])]
        if tuple(prefix[:len(args.prefix)])!=tuple(args.prefix[:len(prefix)]): continue
        state=fast.params(X); U,V=fast.cutoff(X,state,N)
        children=fast.live_children(N,U)
        if verify<args.check:
            slowstate=slow.params(X);su,sv=slow.cutoff(X,slowstate,N)
            S,Z,O,c=slowstate
            sc=[p for p in slow.range_candidates(X,O,S,N,su) if not slow.skip(p,set(X),S,Z)]
            assert (su,sv,sc)==(U,V,children),(X,N,(su,sv,sc),(U,V,children))
            verify+=1
        count+=1; leaves+=not children; maximum=max(maximum,len(X))
        row=json.dumps([N,X,U,V,children],separators=(',',':')).encode()+b'\n'
        r.update(row)
        delta=U-N
        while delta>=128:
            f.write(bytes([128+(delta%128)]));delta//=128
        f.write(bytes([delta]))
        if justroot or len(prefix)<3:
           print('initial',prefix,U,children,flush=True)
        justroot=False
        for p in reversed(children):frontier.append(([p]+X,p+1))
        if count%10000==0:print('rows',count,round(time.monotonic()-start,1),len(frontier),flush=True)
    out=dict(nodes=count,leaves=leaves,deepest=maximum-4,verified=verify,frontier=frontier,sha256_rows=r.hexdigest(),elapsed_seconds=time.monotonic()-start,status='COMPLETE_NUMERIC' if not frontier else 'PARTIAL_NUMERIC')
    Path(args.output+'.json').write_text(json.dumps(out,indent=2))
    print(out,flush=True)
if __name__=='__main__':run()
