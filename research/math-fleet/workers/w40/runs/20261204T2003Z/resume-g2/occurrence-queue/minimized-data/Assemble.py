"""Build exact-core computational certificates with the original reflection and all-pairs coverage theorem."""
from pathlib import Path
import re,sys
q=Path(__file__).resolve().parent
source,data,out=map(Path,sys.argv[1:4])
s=source.read_text(); src=data.read_text().split('\n',1)[1]
a=s.index('namespace W40PairFilter');b=s.index('namespace W40FullPairs',s.index('end W40Filter'))
s=s[:a]+src+(q/'Decode.lean.in').read_text()+'\n'+s[b:]
a=s.index('private def gaps :');b=s.index('private def point',a);s=s[:a]+s[b:]
a=s.index('def parse : Nat → Nat → Option (W40ProgramSearch.Plan');b=s.index('end W40FullPairs',a)
s=s[:a]+'''def record := W40ExactCodec.key
def treePlan : W40ExactCodec.Tree → W40ProgramSearch.Plan
  | .leaf => .leaf
  | .fork v a b => .split (pivotAtom (v/2-1),!(v.testBit 0)) (treePlan a) (treePlan b)
'''+s[b:]
a=s.index('def rawSearch (i');b=s.index('def block (j',a)
s=s[:a]+'''def single (i : Nat) : Bool :=
  if i < 1899 then
    let p := cube (left (record i))
    let q := cube (right (record i))
    let ids := W40ExactCodec.core i
    if W40ExactCodec.direct i then W40PairMask.checked p q ids
    else match W40ExactCodec.plan i with
      | none => false
      | some t => W40FastDenseTreeGeometry.checked p q ids (treePlan t)
  else true
'''+s[b:]
a=s.index('theorem fromSearch {i');b=s.index('end W40FullPairs',a)
s=s[:a]+'''theorem pair_target {i : Nat} (low : i < 1899) (passes : Passed) {h : Coloring}
    (hp : Holds h (cube (left (record i)))) (hq : Holds (mirror h) (cube (right (record i)))) :
    Target h := by
  have ok := checked low passes
  simp only [single,if_pos low] at ok
  by_cases d : W40ExactCodec.direct i
  · simp only [if_pos d] at ok
    intro packet h67 h78 h5 h8
    exact W40PairMask.outcome ok h packet (fixedUnits_hold h67 h78 h5 h8) hp hq
  · simp only [if_neg d] at ok
    cases e : W40ExactCodec.plan i with
    | none => simp [e] at ok
    | some t =>
      apply W40FastDenseTreeGeometry.target (ids:=W40ExactCodec.core i) (t:=treePlan t) _ hp hq
      simpa only [e] using ok
'''+s[b:]
from routing import deduplicate
s=deduplicate(s)
if len(sys.argv)>4 and sys.argv[4]=='common':
 s='import Init\n'+s.split('\n',1)[1].split('namespace W40FullCover')[0]
out.write_text(s);print(len(s.encode()),out)
