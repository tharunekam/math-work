"""Emit full historical reuse and, separately, an interface-only check with an explicit prior theorem parameter."""
from pathlib import Path
import hashlib,sys
here=Path(__file__).resolve().parent
old=(here/'MergedProof.lean').read_bytes()
assert hashlib.sha256(old).hexdigest()=='a04d78adc2d0f7f0fe27edd1bcd727169b3b75e456c0a7bd9e5367cb4af46453'
old=old.decode()
high=Path(sys.argv[1]).read_text()
ctx=high[high.index('structure Ctx ('):high.index('theorem incl {')]
cut=(here/'Cut.lean').read_text().removeprefix('import Init\n')
close=(here/'Canonical.fragment.lean').read_text()
sig=old[old.index('theorem excluded {'):old.index(' : False := by',old.index('theorem excluded {'))]
sig=sig.removeprefix('theorem excluded ')+ ' : False'
h3='OMA.H3H2_H1_H3'
hs=old[old.index('def isBad ('):old.index('\ndef stepP (')]
assert 'def mustKill' in hs
def namespaced(scope,src):return '\nnamespace '+scope+'\n'+src+'\nend '+scope+'\n'
ambient=namespaced('SevenHigh',ctx)
# The full old proof retains its original import and all its declarations, including its finite certificate.
(here/'Complete.lean').write_text(old+ambient+cut+'\n'+close)
# The internal certificate through 'excluded' uses only the shared early reduction.
# This variant omits only the old public existential wrapper and its later source import.
body=old.split('\n',1)[1].split('theorem result : OMA.R_Erdos1052_')[0]
early_module='OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1'
(here/'EarlyComplete.lean').write_text('import '+early_module+'\n'+body+'\nend '+h3+'\n'+ambient+cut+'\n'+close)
# This separate theorem universally quantifies the upstream theorem's literal type.
# It checks ambient/argument compatibility without claiming to rerun the old finite certificate.
prior=namespaced(h3,hs+'\nabbrev ExcludedType : Prop := ∀ '+sig.replace(' : False',', False')+'\n')
narrow='import Mathlib.Algebra.BigOperators.Group.List.Lemmas\nimport Mathlib.Algebra.BigOperators.Group.Finset.Basic\nimport Mathlib.Data.Nat.Prime.Basic\nimport Mathlib.Algebra.Group.Nat.Defs\n'
early=close.replace('theorem close {','theorem closeUsing (prior : '+h3+'.ExcludedType) {').replace(h3+'.excluded C.hP','prior C.hP').replace('#print axioms close','#print axioms closeUsing')
(here/'TypedApplication.lean').write_text(narrow+prior+ambient+cut+'\n'+early)
