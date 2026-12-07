"""Check the new soundness chain relative to the fifteen unchanged, previously published donor lemmas."""
import hashlib,json,re
from pathlib import Path
d=Path(__file__).resolve().parent;w=d.parent
src=sorted((w/'balanced-repaired/proofs').glob('*.lean'))
sources=[p.read_text() for p in src]
def block(st,pattern):
 m=re.search(r'(?m)^'+pattern+r'[^\n]*(?:\n(?:[ \t]+[^\n]*)?)*',st)
 assert m,pattern
 return m[0].rstrip()
def proof(st,n):return block(st,r'(?:@\[simp\] )?(?:private )?(?:lemma|theorem) '+n+r'\b')
def signature(st,n):
 b=proof(st,n);m=re.search(r'\b(?:lemma|theorem) '+n+r'\b',b);b=b[m.end():]
 return re.split(r' := by\b| :=\n|\n  \|',b,maxsplit=1)[0]
names='bit_or bit_and bit_up tiles_shift_eq tiles_bound tile_bit bit_low low_lt_512 fact_and_left masked_and_M land_lt_of_lt advance_sound splitLanes_sound collect_cover diffuse_bit'.split()
preds='Goal Bit AtBit Fact Masked StateOk ClosedState'.split()
goals=['active_step','reject6_sound','branch','br','packet_sound']
def make(s):
 pre='''prelude
import Verifier
import Init.Classical
import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.Int.Pow
import Init.Data.Nat.Lemmas
import Init.TacticsExtra
import Init.RCases
import Init.Omega
macro "by_contra" h:ident : tactic => `(tactic| refine Classical.byContradiction (fun $h:ident => ?_))
set_option exponentiation.threshold 1024
namespace GreenCore
abbrev lt_of_lt_of_le {a b c : Nat} := @Nat.lt_of_lt_of_le a b c
'''
 defs='\n'.join(block(s,r'def '+n+r'\b') for n in preds)
 fields='class DonorLemmas : Prop where\n'+'\n'.join('  '+n+signature(s,n) for n in names)
 ops='export DonorLemmas ('+' '.join(names)+')\nvariable [DonorLemmas]\n'
 proofs='\n\n'.join(proof(s,n).replace('private theorem packet_sound','theorem packet_sound') for n in goals)
 fields=fields.replace('∃ j < (collect h code s).size,','∃ j, j < (collect h code s).size ∧').replace('∃ y < 2 ^ n,','∃ y, y < 2 ^ n ∧')
 proofs=re.sub(r'(?m)^lemma ', 'theorem ',proofs)
 ops=ops.replace('variable [DonorLemmas]', 'variable [donor : DonorLemmas]\ninclude donor')
 return pre+defs+'\n'+fields+'\n'+ops+proofs+'\n#print axioms reject6_sound\n#print axioms packet_sound\nend GreenCore\n'
contents=make(sources[0])
assert all(make(s)==contents for s in sources)
(d/'SoundnessFromDonor.lean').write_text(contents)
(d/'soundness-extraction.json').write_text(json.dumps(dict(all_four_match=True,donor_hypotheses=names,original_new_proofs=goals,verifier_sha256=hashlib.sha256((d/'Verifier.lean').read_bytes()).hexdigest(),source_sha256=hashlib.sha256(contents.encode()).hexdigest(),logical_scope='All fifteen earlier donor lemma signatures are explicit hypotheses of the conditional soundness theorem.'),indent=2)+'\n')
