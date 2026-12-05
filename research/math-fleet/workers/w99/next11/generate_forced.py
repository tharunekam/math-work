from pathlib import Path
import hashlib,json,sys
here=Path(__file__).resolve().parent
w43,baseline=map(Path,sys.argv[1:])
sys.path.insert(0,str(w43/'generator'))
from durable_sharp_v8_noslot import Model
arith=(w43/'generator/SevenArith.snapshot.lean').read_text()
model=Model('high',arith,2**21,7,16,8,True,True,mersenne_odd_tail=True,reserved_none=True)
root=(11,7,5,23,137,547)
holes,pairs,defs=[],set(),[]
def lean(xs):
    return '['+', '.join(str(x) for x in xs)+']'
def visit(xs,n):
    a,b=(next((p for p in xs if (p+1)%d==0),0) for d in (5,7))
    if 17 in xs or (a==19 and b==13):
        holes.append((xs,n))
        if a==19 and b==13:pairs.add((a,b))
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
tree=visit(root,12)
hsrc=', '.join(f'({lean(x)}, {n})' for x,n in holes)
psrc=', '.join(f'({a},{b})' for a,b in sorted(pairs))
parts=baseline.read_text().split('\nsection\n')
assert hashlib.sha256(baseline.read_bytes()).hexdigest()=='0638933836795df96b80790ffe0ac9dd3716e726e1ceacd6869ab2d61b2528de'
support_end=next(i+1 for i,se in enumerate(parts[1:]) if i>9 and 'theorem sharpSound {m' in se and 'end SevenHighStrong' in se)
assert support_end>12
body='''namespace MathFleet.W99.NextEleven.ForcedSuppliers
open SevenHigh
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000
'''
body+='\n'.join(defs)+f'''

def candidatePairs : List (Nat × Nat) := [{psrc}]
private def holes : List (List Nat × Nat) := [{hsrc}]

theorem checked : SevenHighStrong.sharpCheck holes 64 {lean(root)} 12 {tree} = true := by decide +kernel

theorem covered : holes.all (fun h => h.1.contains 17 ||
    candidatePairs.any (fun t => h.1.contains t.1 && h.1.contains t.2)) = true := by decide +kernel

'''
tail=(here/'ForcedSuppliersTail.lean.in').read_text()
data_sections=[parts[i+1] for i in (3,4,5,9)]
data='import Mathlib.Data.Nat.BinaryRec\n\n'+''.join('section\n'+sec for sec in data_sections)+body+'end MathFleet.W99.NextEleven.ForcedSuppliers\n#print axioms MathFleet.W99.NextEleven.ForcedSuppliers.checked\n#print axioms MathFleet.W99.NextEleven.ForcedSuppliers.covered\n'
(here/'ForcedSuppliersData.lean').write_text(data)
header=parts[0].split('/-!')[0]+'/-! Forced suppliers 19 and 13 using W43 arithmetic adapted from @nocluetoday PR 52334, the split by @alanaut24 and restored context of W99. -/\n\n'
full=header+''.join('section\n'+sec for sec in parts[1:support_end+1])+body+tail
(here/'ForcedSuppliers.lean').write_text(full)
receipt={'root':list(root),'first_missing_at_least':12,'internal_nodes':len(defs),'holes':len(holes),'terminal_pairs':sorted(pairs),'lean_sha256':hashlib.sha256(full.encode()).hexdigest(),'data_sha256':hashlib.sha256(data.encode()).hexdigest(),'checked_baseline_sha256':hashlib.sha256(baseline.read_bytes()).hexdigest(),'verification':'untrusted generation; see separate Lean receipts'}
(here/'forced-supplier-generation.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(receipt)
