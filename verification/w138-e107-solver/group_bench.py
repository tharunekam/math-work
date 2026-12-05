"""Produce a small closed Lean test for a complete actual RUP pool, preserving all earlier-row guards."""
import sys,json,gzip,tempfile
from pathlib import Path
root=Path('research/math-fleet/workers/w93').resolve()
sys.path[:0]=[str(Path('verification/w138-e107-solver').resolve()),str(root/'replay'),str(root)]
import solve
from trim import trim_lrat
def bench(cert,g,group,dest,import_module):
  with tempfile.NamedTemporaryFile() as f:
    f.write(gzip.decompress(cert.read_bytes()));f.flush()
    v,rows,base,steps=trim_lrat(f.name)
  ids=base+[j for j,_,_ in steps];off={j:i for i,j in enumerate(ids)}
  clauses=[rows[i-1][1] for i in base]+[c for _,c,_ in steps]
  keys=sorted({abs(x) for c in clauses for x in c});m={v:i for i,v in enumerate(keys)}
  cs=[[2*m[abs(x)]+(x>0) for x in c] for c in clauses]
  reasons=[[off[h] for h in hs] for _,_,hs in steps]
  a=len(base)+g*group;n=min(group,len(ids)-a);pool=sorted({j for h in reasons[g*group:g*group+n] for j in h})
  earlier=sorted([j for j in pool if j<a]);E=len(earlier)
  allrows=earlier+list(range(a,a+n));ren={j:i for i,j in enumerate(allrows)}
  p=[ren[j] for j in pool];current=[cs[j] for j in allrows];lines=[f"import {import_module}","namespace Bench"]
  for k in range(0,len(current),32):
     arr=','.join('['+','.join(map(str,c))+']' for c in current[k:k+32])
     lines.append(f'def b{k//32} : Array (List Nat) := #[{arr}]')
  def tree(l,h):
    if l+1==h:return f'b{l}'
    mid=(l+h)//2;return f'(if i < {mid*32} then {tree(l,mid)} else {tree(mid,h)})'
  lines.extend([f'def db (i : Nat) := ({tree(0,(len(current)+31)//32)}).getD (i%32) []',
                'def opp (l : Nat) := if l%2 = 0 then l+1 else l-1',
                'def pins : List Nat := ['+','.join(map(str,p))+']',
                'set_option maxRecDepth 100000 in','set_option maxHeartbeats 0 in',
                f'theorem checked : W138Parallel.GroupOK db opp {E} {n} {2*len(keys)} 32 pins := by decide +kernel',
                '#print axioms checked','end Bench'])
  dest.write_text('\n'.join(lines)+'\n');print({'original_first':a,'original_last':a+n-1,'earlier_pool':E,'pool_rows':len(p),'total_original_atoms':len(keys),'bytes':dest.stat().st_size},flush=True)
if __name__=='__main__':bench(Path(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),Path(sys.argv[4]),sys.argv[5])
