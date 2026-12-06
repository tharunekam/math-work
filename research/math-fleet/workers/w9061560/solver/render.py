"""Emit the registered P110 endpoint with independently generated branch data."""
from pathlib import Path
import argparse
import hashlib
import json
from more_splits import additional_splits
from pack_fixture import DECODER, parse, render

DONOR='7ea864b5829ada58849c37774c02feb6ed683ee6'
TARGET='Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H2.R1.H4'
PARENT=TARGET.rsplit('.',1)[0].replace('.','_')
HEADER=f'''import OMAReductions.R_{PARENT}

/-!
# Finite coloring certificate for `{TARGET}`

The reduction is by @gw2dzs2c2b-oss. This proof extends the coloring with a blue
cell at 217 and checks each branch of a new decision tree. The lane-parallel
unit-propagation checker is by Michael Siebert. The arbitrary-first-red bridge
is by @minimumnz, whose neighboring proof contains the checker and bridge.
https://github.com/lefttosolve2/open-math-agents/blob/{'eb5087d11701505e9f505648947bec3ac412dfe2'}/proofs/Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H1.R1.H4.R1.H3.lean
-/
'''
def gitblob(data):
    return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()

def main(a):
    donor=a.donor.read_bytes()
    assert gitblob(donor)==DONOR
    text=donor.decode()
    support=text[text.index('namespace OMA.W315FirstRed'):text.index('lemma k (g h c : Nat)')]
    depth=len(a.rounds)-1
    support=additional_splits(support,depth)
    tree,stat=render(parse(a.tree.read_bytes()),a.mode)
    assert stat['slow_blocks']==0
    rounds=' '.join(str(x) for x in a.rounds)
    if a.mode=='base92':
        kernel=DECODER+f'''\nlemma kS (g h : Nat) (code : String) {{s : Nat × Nat}}
    (hk : reject{depth} 218 g {rounds} h (unpackCode code) s = true := by decide +kernel) : ClosedState 218 s :=
  reject{depth}_sound (by decide) hk
'''
    else:
        kernel=f'''lemma k (g h c : Nat) {{s : Nat × Nat}}
    (hk : reject{depth} 218 g {rounds} h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject{depth}_sound (by decide) hk
'''
    red=sum(1<<x for x in [108,110]);blue=sum(1<<x for x in [97,103,109,217])
    body=f'''
def rootR110 : Nat := {hex(red)}
def rootB110 : Nat := {hex(blue)}

lemma r_bits110 : ∀ x : Fin 218, Bit rootR110 x.val → x.val = 108 ∨ x.val = 110 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits110 : ∀ x : Fin 218, Bit rootB110 x.val → (108 < x.val ∧ x.val < 110) ∨ x.val = 217 ∨ x.val ∈ ([97, 103] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed110 : ClosedState 218 (rootR110, rootB110) :=
{tree}

end OMA.W315FirstRed

theorem OMA.solution : OMA.R_{PARENT}.H4 :=
  fun r h108 hp hmid h3 h15 e1 e2 =>
    OMA.W315FirstRed.closed_to 110 (by decide) [] [97, 103] (by decide)
      OMA.W315FirstRed.r_bits110 OMA.W315FirstRed.b_bits110 OMA.W315FirstRed.closed110
      r h108 hp hmid (by simp)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15
'''
    result=(HEADER+'\n'+support+kernel+body).encode()
    a.out.write_bytes(result)
    stat.update(source_bytes=len(result),source_blob=gitblob(result),source_sha256=hashlib.sha256(result).hexdigest())
    print(json.dumps(stat,sort_keys=True))

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('donor',type=Path);p.add_argument('tree',type=Path);p.add_argument('out',type=Path)
    p.add_argument('--mode',choices=['hex','base92'],default='base92');p.add_argument('--rounds',type=int,nargs='+',default=[3,2,2,5]);main(p.parse_args())
