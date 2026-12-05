"""Minimize assumptions using incremental Z3 and save the pair-root coverage after each core."""
from pathlib import Path
from ctypes import *
from collections import Counter
import sys,random,json,time
from functools import cache
d=Path(sys.argv[1]).resolve()
z=CDLL('/lib/x86_64-linux-gnu/libz3.so.4')
P=c_void_p;U=c_uint;I=c_int;L=POINTER(P)
def api(n,rest,args):
 f=getattr(z,'Z3_'+n);f.restype=rest;f.argtypes=args;return f
cfg=api('mk_config',P,[])()
ctx=api('mk_context',P,[P])(cfg)
s=api('mk_solver',P,[P])(ctx)
api('solver_inc_ref',None,[P,P])(ctx,s)
bs=api('mk_bool_sort',P,[P])(ctx)
mk_sym=api('mk_int_symbol',P,[P,I]);mk_var=api('mk_const',P,[P,P,P])
neg=api('mk_not',P,[P,P]);disj=api('mk_or',P,[P,U,L])
append=api('solver_assert',None,[P,P,P]);check=api('solver_check_assumptions',I,[P,P,U,L])
getcore=api('solver_get_unsat_core',P,[P,P]);size=api('ast_vector_size',U,[P,P]);get=api('ast_vector_get',P,[P,P,U])
lits={}
for j in range(1,1041):
 a=mk_var(ctx,mk_sym(ctx,j),bs);lits[j]=a;lits[-j]=neg(ctx,a)
reverse={v:k for k,v in lits.items()}
def vec(args):return (P*len(args))(*(lits[a] for a in args))
for row in (d/'rows.cnf').read_text().splitlines()[1:]:
 clause=list(map(int,row.split()[:-1]));append(ctx,s,disj(ctx,len(clause),vec(clause)))
def test(a):
 status=check(ctx,s,len(a),vec(a))
 if status==1:return None
 if status!=-1:raise ValueError(status)
 c=getcore(ctx,s);return set(reverse[get(ctx,c,j)] for j in range(size(ctx,c)))
roots=[frozenset(map(int,x.split()[2:])) for x in (d/'roots.txt').read_text().splitlines()]
freq=Counter(v for r in roots for v in r)
single=json.loads((d/'single-root.json').read_text());snd=(d/'cubes.txt')
cubes={r[0]:frozenset(map(int,r[1:]))for s in snd.read_text().splitlines()if (r:=s.split())}
orig=[cubes[n] for n in single['left_or_right_unsat']]
seed=int(sys.argv[2]) if len(sys.argv)>2 else 0
rng=random.Random(seed);keys=list(range(len(roots)));rng.shuffle(keys)
candidates=orig+[roots[k] for k in keys]
covered=set();cores=[];start=time.monotonic()
for i,a in enumerate(candidates):
 if any(c<=a for c in cores):continue
 c=test(a)
 if c is None:raise ValueError((i,a))
 c=frozenset(c); noise={v:rng.random() for v in c}
 for v in sorted(c,key=lambda v:(freq[v]*(.65+.7*noise[v]),v)):
  if v in c and (small:=test(c-{v})) is not None:c=frozenset(small)
 cores.append(c)
 covered.update(j for j,r in enumerate(roots)if c<=r)
 out={'seed':seed,'cores':len(cores),'covered_pairs':len(covered),'seconds':round(time.monotonic()-start,3),'clauses':[sorted(c)for c in cores]}
 (d/f'mincores-{seed}.json').write_text(json.dumps(out)+'\n')
 if i%100==0:print(i,len(cores),len(covered),flush=True)
 if len(covered)==len(roots):break
print('complete',len(cores),len(covered),Counter(len(c)for c in cores))
