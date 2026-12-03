"""Emit trusted per-degree Lean checks from the finite clipped-grid witness."""
import argparse, json
from pathlib import Path
from sys import path

root=Path(__file__).resolve().parent.parent
path.insert(0,str(root))
from check_group_data import gap
rows=[json.loads(x) for x in (root/'group-refs-witness.jsonl').read_text().splitlines()]

def arr(v):return '#['+','.join(str(t) for t in v)+']'

def prelude(imports):
 return [*(f'import {x}' for x in imports),'','namespace MO121687.FiniteGrid','open MO121687.TopBox','open MO121687.GridDP','set_option maxHeartbeats 0','set_option maxRecDepth 10000000','']

def write(name,lines):
 (root/(name+'.lean')).write_text('\n'.join(lines+['end MO121687.FiniteGrid'])+'\n')

def row_witnesses(out,index,d):
 r=rows[index];g=r['g'];a,c=r['lower'];A,C=r['upper'];h,w=A-a+1,C-c+1
 rn=f'r{index:03d}'; p=f'b{index:03d}d{d}'
 out.extend([f'private def {p}W : Grid := fun i j =>',
   f'  (weight {rn}.us i : ℤ)*weight {rn}.vs j*cachedGap {g} {d} ({a}+i) ({c}+j)',
   f'private def {p}P0 : Array ℤ := Array.replicate {w+1} 0',
   f'private theorem {p}H0 : Fast.rows {w} {p}W 0 = {p}P0 := rfl'])
 prev=[0]*(w+1);us,vs=r['us'],r['vs']
 for i in range(h):
  suf=0;new=[prev[0]]
  for k in range(1,w+1):
   j=w-k;suf+=us[i]*vs[j]*gap(g,d,a+i,c+j)
   new.append(min(new[-1],prev[k]+suf))
  value=f'Array.replicate {w+1} 0' if not any(new) else arr(new)
  out.extend([f'private def {p}P{i+1} : Array ℤ := {value}',
      f'private theorem {p}H{i+1} : Fast.rows {w} {p}W {i+1} = {p}P{i+1} := by',
      f'  change (Fast.scan {w} ({p}W {i}) (Fast.rows {w} {p}W {i}) {w}).values = _',
      f'  rw [{p}H{i}] <;> decide +kernel'])
  prev=new
 assert prev[-1]>=0
 out.extend([f'theorem cert_{index}_{d} : coreCheck {rn} {d} = true := by',
  f'  change decide (0 ≤ Fast.read (Fast.rows {w} {p}W {h}) {w}) = true',
  f'  rw [{p}H{h}] <;> decide +kernel'])

def capsule(g):
 U,V=next(r['caps'] for r in rows if r['g']==g)
 out=prelude(['CoreResult','Mathlib.Tactic.IntervalCases'])
 for d in range(2,3*g+1):
  out.append(f'private theorem cap_{g}_{d} : capCheck {g} {d} {U} {V} = true := by decide +kernel')
 out.extend([f'theorem caps_{g} : CapOK {g} {U} {V} := by','  intro d hd htop',f'  change d ≤ {3*g} at htop','  interval_cases d'])
 for d in range(2,3*g+1):out.append(f'  · exact capCheck_sound cap_{g}_{d}')
 write(f'FiniteCaps{g}',out)

def record(index,d0=None,d1=None,force_rows=False):
 r=rows[index];g=r['g'];rn=f'r{index:03d}';a,c=r['lower'];A,C=r['upper'];h,w=A-a+1,C-c+1
 full=d0 is None
 d0=2 if full else d0;d1=3*g if full else d1
 name=f'FiniteCore{index:03d}' if full else f'FiniteCore{index:03d}D{d0}To{d1}'
 out=prelude([f'FiniteCaps{g}'] if full else ['CoreResult'])
 for d in range(d0,d1+1):
  if r['method']=='degree' and (force_rows or h*w>220):
   row_witnesses(out,index,d)
  else:out.append(f'theorem cert_{index}_{d} : coreCheck {rn} {d} = true := by decide +kernel')
 if full:
  out.extend([f'theorem result_{index} : CoreResult {rn} := by',f'  refine ⟨caps_{g},?_⟩','  intro d hd htop',f'  change d ≤ {3*g} at htop','  interval_cases d'])
  for d in range(d0,d1+1):out.append(f'  · exact cert_{index}_{d}')
 write(name,out)

if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--g',type=int);p.add_argument('--record',type=int);p.add_argument('--degrees',nargs=2,type=int);p.add_argument('--force-rows',action='store_true');ap=p.parse_args()
 if ap.g is not None:
  capsule(ap.g)
  for idx,r in enumerate(rows):
   if r['g']==ap.g:record(idx)
 else:
  record(ap.record,*(ap.degrees or [None,None]),force_rows=ap.force_rows)
