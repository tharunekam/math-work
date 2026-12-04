"""Link previously checked opaque Strong computation theorems to their mathematics."""
import hashlib
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parent
parent = root.parent
run = parent.parents[1]
sha = lambda s: hashlib.sha256(s.encode()).hexdigest()
origin = (run / 'optimized/SevenHighStrong.lean').read_text()
staging = (run / 'proof_composition/sharp/strong_staging/SevenHighStrongData.lean').read_text()
symbols = ['threeCapacity', 'classNumerator', 'classDenominator', 'sharpOk', 'sharpCheck']
linked = origin
binding = {}
for name in symbols:
    pattern = rf'(?ms)^def {name}\b.*?(?=^(?:def |theorem |end ))'
    original = re.search(pattern,origin).group(0).strip()
    staged = re.search(pattern,staging).group(0).strip()
    assert original == staged, name
    binding[name] = sha(staged)
    linked = re.sub(pattern,'',linked,count=1)
linked = 'import SevenHighStrongData\n' + linked
(root/'SevenHighStrongLinked.lean').write_text(linked)
(root/'binding.json').write_text(json.dumps({'mathematical_source_sha256':sha(origin),'staging_source_sha256':sha(staging),'linked_mathematical_source_sha256':sha(linked),'moved_exactly':binding},indent=2)+'\n')

def theorem_slice(path, start, end):
    body = path.read_text()
    return body[body.index('theorem '+start):body.index('\nend '+end)]

header = '''set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
'''
prior = 'namespace SevenHigh.InitialChildren\nopen SevenHigh\n\n'
prior += theorem_slice(parent/'HighChildrenSound.lean','seven_excluded','SevenHigh.InitialChildren') + '\n\n'
prior += theorem_slice(parent/'five_branch/FiveChildrenSound.lean','eleven_after_five_excluded','SevenHigh.InitialChildren')
prior += '\nend SevenHigh.InitialChildren\n'
for name in ['seven_excluded','initial_extends_five','initial_forces_five','eleven_after_five_excluded','five_extends_seven','initial_extends_five_seven','initial_forces_seven']:
    prior += '#print axioms SevenHigh.InitialChildren.'+name+'\n'
(root/'InitialLinked.lean').write_text('import SevenHighStrongLinked\nimport FiveChildrenData\n\n'+header+'\n'+prior)
plans = json.loads((parent/'seven_after_five/plan.json').read_text())
base = [7,5,23,137,547]
holes = '['+', '.join(f'({[p]+base}, {p+1})' for p in [11,13,17,19])+']'
node = '.node 20 320 [(11,.cut),(13,.cut),(17,.cut),(19,.cut)]'
parentbody = f'''namespace SevenHigh.RealSiblings
open SevenHigh

def root : SharpCert := {node}
theorem root_checked : SevenHighStrong.sharpCheck {holes} 3 {base} 8 root = true := by decide +kernel

end SevenHigh.RealSiblings
#print axioms SevenHigh.RealSiblings.root_checked
'''
(root/'SevenAfterFiveData.lean').write_text('import SevenHighStrongData\n\n'+header+'\n'+parentbody)
imports = 'import InitialLinked\nimport SevenAfterFiveData\nimport ElevenSiblingsData\n'+''.join('import '+p['name']+'\n' for p in plans)
body = '\n'.join(p['sound_body'] for p in plans)
proof = f'''
namespace SevenHigh.RealSiblings
open SevenHigh

theorem initial_extends_eleven {{m : Nat}} {{P : Finset Nat}} (C : Ctx P m)
    (state : St P [23,137,547] [3] 3) : St P {[11]+base} [3] 12 := by
  have s := InitialChildren.initial_extends_five_seven C state
  by_contra missing
  refine SevenHighStrong.sharpSound C {holes} ?_ 3 {base} 8 root root_checked s
  intro X N h hs
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h | h | h | h
  · rcases h with ⟨rfl, rfl⟩
    exact missing hs
  · rcases h with ⟨rfl, rfl⟩
    exact P13C0.excluded C hs
  · rcases h with ⟨rfl, rfl⟩
    exact P17C0.excluded C hs
  · rcases h with ⟨rfl, rfl⟩
    exact P19C0.excluded C hs

end SevenHigh.RealSiblings
#print axioms SevenHigh.RealSiblings.initial_extends_eleven
'''
proof += '\nnamespace SevenHigh.ElevenSiblings\nopen SevenHigh\n\n'
proof += theorem_slice(parent/'eleven_after_seven/ElevenSiblingsSound.lean','residual','SevenHigh.ElevenSiblings')
proof += '''
theorem initial_residual {m : Nat} {P : Finset Nat} (C : Ctx P m) (s : St P [23,137,547] [3] 3) :
    St P [13,11,7,5,23,137,547] [3] 14 ∨ St P [17,11,7,5,23,137,547] [3] 18 :=
  residual C (RealSiblings.initial_extends_eleven C s)

end SevenHigh.ElevenSiblings
#print axioms SevenHigh.ElevenSiblings.residual
#print axioms SevenHigh.ElevenSiblings.initial_residual
'''
(root/'SiblingsLinked.lean').write_text(imports+'\n'+header+'\n'+body+proof)
