#!/usr/bin/env python3
"""Generate a small source-bound proof from a completely closed High branch."""
from pathlib import Path
import hashlib,json
root=Path(__file__).resolve().parent
checkpoint=json.loads((root/'child_7/checkpoint.json').read_text())
if checkpoint['status']!='COMPLETE_UNVERIFIED' or checkpoint['frames'] or checkpoint['entered_nodes']!=checkpoint['closed_nodes']:
    raise ValueError('The source search is incomplete')
rows={}
for entry in checkpoint['sealed_chunks']:
    path=root/'child_7/chunks'/entry['file']
    if hashlib.sha256(path.read_bytes()).hexdigest()!=entry['sha256']:raise ValueError('Sealed chunk changed')
    for line in path.read_text().splitlines():
        row=json.loads(line)
        if row['id'] in rows:raise ValueError('Duplicate postorder row')
        rows[row['id']]=row
if len(rows)!=checkpoint['closed_nodes']:raise ValueError('Missing postorder row')
observation=json.loads((root/'root_model.json').read_text());entry=observation['root'];child=observation['child']
assert entry=={'X':[23,137,547],'N':3,'U':8,'V':128,'children':[5,7]}
assert child=={'X':[7,23,137,547],'N':8,'U':14,'V':224,'children':[11,13]}
lines=[];intern={};emitted={}
def render(i):
    row=rows[i]
    kids=[(prime,render(child_id)) for prime,child_id in row['children']]
    key=row['U'],row['V'],tuple(kids)
    if key not in intern:
        name='node'+str(len(intern));intern[key]=name
        branches='['+', '.join(f'({p}, {c})' for p,c in kids)+']'
        lines.append(f'def {name} : SharpCert := .node {row["U"]} {row["V"]} {branches}')
    emitted[i]=intern[key]
    return intern[key]
seven=render(0)
assert len(emitted)==len(rows)
core='''set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
namespace SevenHigh.InitialChildren
open SevenHigh

/-- List exactly the primes retained after the existing computational filters,
checking equality by two-sided membership to allow harmless duplicate candidates. -/
def exactCandidates (X : List Nat) (N U : Nat) (expected : List Nat) : Bool :=
  let S := succProd X
  let known := X.filter (fun q => decide (N ≤ q))
  let cs := (rangeCandidates (X.any seedResidues) (opens X) S N U).filter
    (fun p => !fastSkip known S X.prod p)
  cs.all (fun p => expected.contains p) && expected.all (fun p => cs.contains p)

theorem root_children : exactCandidates [23, 137, 547] 3 8 [5, 7] = true := by decide +kernel
theorem seven_children : exactCandidates [7, 23, 137, 547] 8 14 [11, 13] = true := by decide +kernel

'''+ '\n'.join(lines)+f'''

def sevenCert : SharpCert := {seven}
def initialCert : SharpCert := .node 8 128 [(5, .cut), (7, sevenCert)]

theorem seven_checked : SevenHighStrong.sharpCheck [] 16 [7, 23, 137, 547] 8 sevenCert = true := by decide +kernel

theorem initial_checked : SevenHighStrong.sharpCheck [([5, 23, 137, 547], 6)] 16 [23, 137, 547] 3 initialCert = true := by decide +kernel
'''
proof='''
/-- The entire initial branch beginning with seven is impossible. -/
theorem seven_excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [7, 23, 137, 547] [3] 8 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 16 [7, 23, 137, 547] 8 sevenCert seven_checked
  intro X N h
  simp at h

/-- Every model of the exact initial High state extends its remaining five branch. -/
theorem initial_extends_five {m : Nat} {P : Finset Nat} (C : Ctx P m)
    (state : St P [23, 137, 547] [3] 3) : St P [5, 23, 137, 547] [3] 6 := by
  by_contra missing
  refine SevenHighStrong.sharpSound C [([5, 23, 137, 547], 6)] ?_ 16 [23, 137, 547] 3 initialCert initial_checked state
  intro X N h hs
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  exact missing hs

theorem initial_forces_five {m : Nat} {P : Finset Nat} (C : Ctx P m)
    (state : St P [23, 137, 547] [3] 3) : 5 ∈ P :=
  (initial_extends_five C state).1 5 List.mem_cons_self
'''
for module,imp,extra in [('HighChildrenData','SevenHighStrongData',''),('HighChildrenSound','SevenHighStrong',proof)]:
    names=['root_children','seven_children','seven_checked','initial_checked']+(['seven_excluded','initial_extends_five','initial_forces_five'] if extra else [])
    source='import '+imp+'\n\n/-! Complete seven-node search certificate from the exact initial High state. -/\n\n'+core+extra+'\nend SevenHigh.InitialChildren\n\n'+''.join('#print axioms SevenHigh.InitialChildren.'+n+'\n' for n in names)
    (root/(module+'.lean')).write_text(source)
print(json.dumps({'nodes':len(rows),'unique_stored_nodes':len(intern),'seven_cert':seven,'initial_hole':[[5,23,137,547],6]}))
