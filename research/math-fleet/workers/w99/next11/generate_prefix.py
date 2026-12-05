"""Produce the exact pair of successor states for the 17-absent next-11 branch."""
from pathlib import Path
import hashlib,json,sys
here=Path(__file__).resolve().parent
w43,baseline=map(Path,sys.argv[1:])
sys.path.insert(0,str(w43/'generator'))
from durable_sharp_v8_noslot import Model
arith=(w43/'generator/SevenArith.snapshot.lean').read_text()
model=Model('high',arith,2**21,7,16,8,True,True,mersenne_odd_tail=True,reserved_none=True)
start=(11,7,5,23,137,547)
lhs=(37,31,19,13)+start
rhs=(43,31,19,13)+start
holes,defs=[],[]
def lean(x):return '['+', '.join(str(y) for y in x)+']'
def visit(xs,n):
    if 17 in xs or xs in (lhs,rhs):
        holes.append((xs,n))
        return '.cut'
    s,z,o,c=model.params(xs)
    u,v=model.cutoff(xs,(s,z,o,c),n)
    known={p for p in xs if n<=p}
    branches=[]
    for p in model.range_candidates(xs,o,s,n,u):
        if not model.skip(p,known,s,z):
            branches.append(f'({p}, {visit((p,)+xs,p+1)})')
    name=f'tree{len(defs)}'
    defs.append(f'private def {name} : SharpCert := .node {u} {v} [{", ".join(branches)}]')
    return name
tree=visit(start,12)
hsrc=', '.join(f'({lean(x)}, {n})' for x,n in holes)
parts=baseline.read_text().split('\nsection\n')
baseline_hash=hashlib.sha256(baseline.read_bytes()).hexdigest()
assert baseline_hash=='0638933836795df96b80790ffe0ac9dd3716e726e1ceacd6869ab2d61b2528de'
support_end=next(i+1 for i,se in enumerate(parts[1:]) if i>9 and 'theorem sharpSound {m' in se and 'end SevenHighStrong' in se)
ns='MathFleet.W99.NextEleven.HardPrefix'
body=f'namespace {ns}\nopen SevenHigh\nset_option maxRecDepth 8192\nset_option maxHeartbeats 20000000\n'
body+='\n'.join(defs)+f'''

def left : List Nat := {lean(lhs)}
def right : List Nat := {lean(rhs)}
private def holes : List (List Nat × Nat) := [{hsrc}]
theorem checked : SevenHighStrong.sharpCheck holes 64 {lean(start)} 12 {tree} = true := by decide +kernel
theorem covered : holes.all (fun h => h.1.contains 17 || (h == (left,38) || h == (right,44))) = true := by decide +kernel

'''
data='import Mathlib.Data.Nat.BinaryRec\n\nlocal notation "ℕ" => Nat\n\n'+''.join('section\n'+parts[i+1] for i in (3,4,5,9))+body+f'end {ns}\n#print axioms {ns}.checked\n#print axioms {ns}.covered\n'
# Copy the already assembled restored-state bridge of the earlier supplier result.
tail=(here/'HardPrefixTail.lean.in').read_text()
full=parts[0].split('/-!')[0]+ '/-! Two exact continuation states for the 17-absent next-11 branch. Uses the W43 checker adapted from @nocluetoday and the reduction of @alanaut24. -/\n\n' + ''.join('section\n'+se for se in parts[1:support_end+1])+body+tail
(here/'HardPrefix.lean').write_text(full)
(here/'HardPrefixData.lean').write_text(data)
record={'root':start,'state_left':(lhs,38),'state_right':(rhs,44),'internal_nodes':len(defs),'cut_states':holes,'full_sha256':hashlib.sha256(full.encode()).hexdigest(),'data_sha256':hashlib.sha256(data.encode()).hexdigest(),'baseline_sha256':baseline_hash,'verification':'integer enumeration; Lean receipts separate'}
(here/'hard-prefix-generation.json').write_text(json.dumps(record,indent=2)+'\n')
print(record)
