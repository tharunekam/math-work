"""Assemble the exact H2 candidate and separately expose its soundness-only fixture."""
from pathlib import Path
import re,json,hashlib,argparse
here=Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
parser.add_argument('w43',type=Path)
parser.add_argument('hard_prefix',type=Path)
parser.add_argument('prior17',type=Path)
parser.add_argument('parts',type=Path)
parser.add_argument('fragment',type=Path)
parser.add_argument('output',type=Path)
args=parser.parse_args()
prefix=args.hard_prefix.read_text()
prior=args.prior17.read_text()
root=args.w43
dirs=['optimized','bridge','proof_composition','proof_composition/sharp','proof_composition/sharp/strong_staging','proof_composition/rank','proof_composition/automatic']
embedded={'SevenHighStrong','SevenHighStrongData','SevenHigh','SevenHighData','SevenArith','SevenModThreePotential','SevenReservedTail','SevenReservedCore','SevenMersenneTail','SevenSeedBudget','FermatCore','FermatComposite'}
added=[]
def scope(s):
    lines=[];options={}
    for line in s.replace('/-!','/-').splitlines():
        if line.startswith(('import ','#print ','local notation "ℕ"','set_option autoImplicit')):continue
        option=re.fullmatch(r'set_option ([\w.]+) (\d+)',line)
        if option:options[option[1]]=option[2];continue
        if re.match(r'^(?:(?:private|protected|noncomputable) )?(?:def|theorem|lemma|structure|inductive|abbrev|instance)\b',line):
            lines.extend(f'set_option {k} {v} in' for k,v in options.items())
        lines.append(line)
    return 'section\n'+'\n'.join(lines)+'\nend\n'
modules={}
def add(n):
    if n in embedded or n in modules or n.split('.')[0] in {'Mathlib','OMA','OMAReductions','Lean','Init','Std'}:return
    f=next(root/d/(n+'.lean') for d in dirs if (root/d/(n+'.lean')).is_file())
    s=f.read_text()
    for dep in re.findall(r'^import (\S+)',s,re.M):add(dep)
    modules[n]=scope(s)
for entry in ['SevenHighGlobal','AutomaticCutoff']:add(entry)
body=prefix+''.join(modules.values())
override=(root/'generator/complete_high_boundary_override.txt').read_text().replace('private def correctedCut','def correctedCut').replace('globalGuard','SevenHighGlobal.sharpOk')
body+='\nnamespace W99.High\n'+override+'\nend W99.High\n'
# Credit and named Stage 1 integration can be audited separately from the numerical claims.
a=prior.index('namespace OMA.OddBothSearch')
b=prior.index('end OMA.OddBothSearch',a)+len('end OMA.OddBothSearch')
c=prior.index('namespace MathFleet.W99.NextEleven',b)
body+=scope(prior[a:b])+scope(prior[c:])
fixture=body+'\n#print axioms SevenHighGlobal.sharpSound\n#print axioms MathFleet.W99.NextEleven.seventeen_impossible\n'
args.output.mkdir(exist_ok=True,parents=True)
(args.output/'GlobalBridge.lean').write_text(fixture)
parts=args.parts.read_text()
starts=list(re.finditer(r'^private def s(\d+)H ',parts,re.M))
blocks={int(m[1]):parts[m.start():starts[i+1].start() if i+1<len(starts) else parts.index('end W99.HighParts',m.start())] for i,m in enumerate(starts)}
frag=args.fragment.read_text()
required=set()
def use(k):
    if k in required:return
    required.add(k)
    for sub in re.findall(r'\bs(\d+)C\s+C\b',blocks[k]):use(int(sub))
for k in re.findall(r'\bs(\d+)C\s+C\b',frag):use(int(k))
body+=parts[:starts[0].start()]+''.join(blocks[k] for k in sorted(required,reverse=True))+'end W99.HighParts\n'+frag
target='Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R3.H3.R2.H2'
ns='OMA.R_'+target.rsplit('.',1)[0].replace('.','_')
body+=f'''
theorem OMA.solution : {ns}.H2 := by
  intro a P _prime large hp eq _floor hmod pos neg
  have ha : 256 ≤ a := Nat.le_trans (by decide : 256 ≤ 2^80) large.le
  have ho : a%2=1 := by omega
  by_cases h17 : 17 ∈ P
  · exact MathFleet.W99.NextEleven.seventeen_impossible ha ho hp eq
      (pos (by decide)) (pos (by decide)) (pos (by decide)) h17
  have C := MathFleet.W99.odd_context ha ho hp eq
  rcases MathFleet.W99.NextEleven.HardPrefix.canonical_two_states ha ho hp eq pos neg h17 with left | right
  · exact W99.HighParts.next37 C left
  · exact W99.HighParts.next43 C right
'''
# Convert the top-level global resource settings of HardPrefix to declaration-scoped annotations.
primary=body.splitlines()
output=[]
options={}
for line in primary:
    if line.startswith('#print '):continue
    m=re.fullmatch(r'set_option (maxRecDepth|maxHeartbeats) (\d+)',line)
    if m:options[m[1]]=m[2];continue
    if line=='end MathFleet.W99.NextEleven.HardPrefix':options.clear()
    if options and re.match(r'^(?:private )?(?:def|theorem) ',line):
        output.extend(f'set_option {k} {v} in' for k,v in options.items())
    output.append(line)
proof='\n'.join(output)+'\n'
(args.output/(target+'.lean')).write_text(proof)
record={'target':target,'components':sorted(required),'global_modules':list(modules),'component_count':len(required),'full_sha256':hashlib.sha256(proof.encode()).hexdigest(),'bridge_sha256':hashlib.sha256(fixture.encode()).hexdigest(),'arithmetic':'previous W43 data corrected and integer-replayed across 546683 + 293164 reachable nodes; arithmetic and theorem await full kernel check'}
(args.output/'mapping.json').write_text(json.dumps(record,indent=2)+'\n')
print(record['component_count'],record['full_sha256'],record['bridge_sha256'])
