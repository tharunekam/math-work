"""Insert independently replayed single-split chains in the registered 990-case Lean candidate."""
from pathlib import Path
from hashlib import sha256
import argparse,json

def replace_once(text,old,new):
    if text.count(old)!=1:raise ValueError("unrecognised insertion site: "+old[:100])
    return text.replace(old,new)

def encode_chain(ids):
    assert 0<len(ids)<256 and all(0<=x<=9552 for x in ids)
    packed = len(ids) + (sum(x << (14*i) for i,x in enumerate(ids)) << 8)
    assert [(packed >> (8+14*i)) % 16384 for i in range(packed%256)]==ids
    return hex(packed)

p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('packet',type=Path);p.add_argument('output',type=Path);p.add_argument('--probe',action='store_true');p.add_argument('--receipt',type=Path);args=p.parse_args()
folder=Path(__file__).resolve().parent
data=json.loads(args.packet.read_bytes());raw=args.source.read_bytes();old=raw.decode()
digest=lambda v: sha256(v).hexdigest()
assert digest(raw)==data['sources']['final']=='af6d6b48dae8b7fcdbd35a570a155189585e9195ecea82a47cf3abfbc35a88c8'
assert digest(args.packet.read_bytes())=='f8ce25518c3dc2fad8943304590f41d20b9c78c7fad44ab4a2961c01b5454fe1'
generic=(folder/'SplitSound.lean.inc').read_text()
lines=['private def splitHints : Nat → Option (Nat × Nat × Nat)']
for r in data['rows']:
    lines.append(f"  | {r['caseIndex']} => some ({r['pivot']}, {encode_chain(r['trueParents'])}, {encode_chain(r['falseParents'])})")
lines.append('  | _ => none\n');hint='\n'.join(lines)
old_def="""private def complete (i : Fin 990) : Prop :=
  let db := caseDB selectedBase (unitsAt i.val)
  let ss := hybridTrace i
  readClause (replay db ss) (db.size + ss.length - 1) = empty"""
new_def="""private def complete (i : Fin 990) : Prop :=
  splitChecks (caseDB selectedBase (unitsAt i.val)) (fun _ => hybridTrace i)
    (splitHints i.val) = true"""
old_use="""  have invalid := refute (v := valuation h) (caseDB selectedBase (unitsAt i.val)) (hybridTrace i)
    ((caseDB selectedBase (unitsAt i.val)).size + (hybridTrace i).length - 1) (allCases i)"""
new_use="""  have invalid := splitChecks_sound (v := valuation h) (caseDB selectedBase (unitsAt i.val))
    (fun _ => hybridTrace i) (splitHints i.val) (allCases i)"""
if args.probe:
    good=encode_chain([1,3,4]); other=encode_chain([0,2,4]); bad=encode_chain([0,2])
    indices="["+", ".join(str(r["caseIndex"]) for r in data["rows"])+"]"
    tests=f"""
private theorem dispatchDomain :
    ((List.range 990).filter fun i => (splitHints i).isSome) = {indices} := by decide +kernel

private def controlDB : Array Clause := #[⟨6,0⟩,⟨4,2⟩,⟨2,4⟩,⟨0,6⟩]
private theorem controlChecks :
    splitChecks controlDB (fun _ => []) (some (1,{good},{other})) = true := by decide +kernel
private theorem controlSound (v : Nat → Bool) : ¬ Valid v controlDB :=
  splitChecks_sound controlDB (fun _ => []) (some (1,{good},{other})) controlChecks
private theorem missingUnitRejected :
    splitChecks controlDB (fun _ => []) (some (1,{good},{bad})) = false := by decide +kernel
#print axioms splitChecks_sound
#print axioms dispatchDomain
#print axioms controlSound
#print axioms missingUnitRejected
end SplitIntegrationCheck
"""
    text='import CoreTraceAndFleet\n\nnamespace SplitIntegrationCheck\nopen OMA.E107TraceSolver Fleet107\n\n'+generic+'\n'+hint+'\n'+tests

else:
    text=replace_once(old,old_def,generic+'\n'+hint+'\n'+new_def)
    text=replace_once(text,old_use,new_use)
    # Enforce exact round-trip to the frozen solver, its 101 direct proofs, formula and target.
    assert replace_once(replace_once(text,generic+'\n'+hint+'\n'+new_def,old_def),new_use,old_use)==old
out=text.encode();assert len(out)<=524288
args.output.write_bytes(out)
report={'input_sha256':digest(raw),'packet_sha256':digest(args.packet.read_bytes()),'generic_proof_sha256':digest(generic.encode()),'native_probe':args.probe,'output_sha256':digest(out),'output_bytes':len(out),'single_split_cases':len(data['rows']),'original_direct_cases':101,'remaining_fallback_cases':990-101-len(data['rows']),'round_trip_verified':not args.probe}
if args.receipt:args.receipt.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report))
