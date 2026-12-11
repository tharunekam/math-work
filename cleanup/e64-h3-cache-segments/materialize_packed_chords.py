from pathlib import Path
from hashlib import sha256
import json, sys
root=Path(sys.argv[1]); fragment=Path(sys.argv[2]).read_text(encoding='utf-8'); out=Path(sys.argv[3]);out.mkdir(parents=True,exist_ok=True)
expected={'DirectSegmentCandidate':'58c712ff18fd257652a511146ba84810a8cf148da206de77fdb85e6c549541de','DirectSegmentPrefix':'29f6d564c0b807ba3136187d2171cf10e988cd1593e601c0d8f2872e7fccfec0','FirstDirectSegment':'d944da16544fcdac7d6fbfa0a5ad8f18f9fa2b4c89c95d804ba2cd1527cdacd3','GlobalWorstDirectSegment':'1493bf3c47d563888748fd3aabda679444554377a4ad56a57cb11bb66013f209'}
packed='''def PackedBoard.packedSweep (b : PackedBoard) (start active : Nat) : Nat :=
  W402.EndpointMasks.jumpSweepRows b.diagram.boundedEdge b.size start active
    (W402.EndpointMasks.jumpChordRowsMask b.rowBits b.size)

theorem PackedBoard.packedSweep_eq (b : PackedBoard) (start active : Nat) :
    b.packedSweep start active = W402.EndpointMasks.jumpSweepAll b.diagram.neighbors
      b.diagram.boundedEdge b.size start active := by
  unfold PackedBoard.packedSweep W402.EndpointMasks.jumpSweepAll
  rw [W402.EndpointMasks.jumpChordRowsMask_eq b.diagram.neighbors b.rowBits b.size
    b.rowBits_mem (fun _ _ h => (Diagram.mem_neighbors.mp h).2.1)]

'''
changes=[('private def jumpSources',fragment+'private def jumpSources'),('''def jumpSweepAll (neighbors : Nat → List Nat) (edge : Nat → Nat → Bool) (size start active : Nat) : Nat :=
  let rows := jumpChordRows neighbors size
  witnessSweep edge start (jumpEmit size) (jumpNext size rows (jumpSources rows size))
    jumpStop 15 ⟨start,2^start,0,[]⟩ active''','''def jumpSweepRows (edge : Nat → Nat → Bool) (size start active : Nat) (rows : List Nat) : Nat :=
  witnessSweep edge start (jumpEmit size) (jumpNext size rows (jumpSources rows size))
    jumpStop 15 ⟨start,2^start,0,[]⟩ active

def jumpSweepAll (neighbors : Nat → List Nat) (edge : Nat → Nat → Bool) (size start active : Nat) : Nat :=
  jumpSweepRows edge size start active (jumpChordRows neighbors size)'''),('unfold jumpSweepAll at gone','unfold jumpSweepAll jumpSweepRows at gone'),('''def PackedBoard.bitSurvivors (b : PackedBoard) (order : Nat) (u : Fin b.size) (flag : Nat → Bool) : Nat :=
  b.diagram.cachedSurvivors order u flag

theorem PackedBoard.bitSurvivors_eq (b : PackedBoard) (order : Nat) (u : Fin b.size) (flag : Nat → Bool) :
    b.bitSurvivors order u flag = b.diagram.cachedSurvivors order u flag := rfl''',packed+'''def PackedBoard.bitSurvivors (b : PackedBoard) (order : Nat) (u : Fin b.size) (flag : Nat → Bool) : Nat :=
  b.packedSweep u.val (b.diagram.namedMask (b.diagram.precheck order u flag))

theorem PackedBoard.bitSurvivors_eq (b : PackedBoard) (order : Nat) (u : Fin b.size) (flag : Nat → Bool) :
    b.bitSurvivors order u flag = b.diagram.cachedSurvivors order u flag := by
  unfold PackedBoard.bitSurvivors Diagram.cachedSurvivors
  rw [b.packedSweep_eq, b.diagram.cachedNeighbors_eq] <;> rfl'''),('''private def packedUpperRow (b : PackedBoard) (u : Fin b.diagram.size) : Finset (Fin b.diagram.size) :=
  upperRow b.diagram b.diagram.markSet u

private theorem packedUpperRow_eq (b : PackedBoard) (u : Fin b.diagram.size) :
    packedUpperRow b u = upperRow b.diagram b.diagram.markSet u := rfl''','''private def packedUpperRow (b : PackedBoard) (u : Fin b.diagram.size) : Finset (Fin b.diagram.size) :=
  let d := b.diagram
  let keep := b.packedSweep u.val (d.namedMask (capacityCandidate d d.markSet u))
  Finset.univ.filter fun v => d.edge u.val v.val = true ∨ d.edge v.val u.val = true ∨
    keep.testBit v.val = true

private theorem packedUpperRow_eq (b : PackedBoard) (u : Fin b.diagram.size) :
    packedUpperRow b u = upperRow b.diagram b.diagram.markSet u := by
  unfold packedUpperRow upperRow capacitySurvivors
  dsimp only
  rw [b.packedSweep_eq, b.diagram.cachedNeighbors_eq] <;> rfl''')]
receipt={'scope':'Candidate generation only; Lean verification required','files':{}}
for label,digest in expected.items():
    data=(root/(label+'.lean')).read_bytes(); assert sha256(data).hexdigest()==digest
    s=data.decode(); old=s
    for a,b in changes:
        assert s.count(a)==1,(label,a[:80],s.count(a));s=s.replace(a,b,1)
    if label=='DirectSegmentPrefix':
        s+='\n#print axioms W402.EndpointMasks.jumpChordRowsMask_eq\n#print axioms W402.LongestPath.PackedBoard.packedSweep_eq\n'
    else:
        marker='namespace W402.LongestPath.Fixed.LocalCertificate.ForcedWire.Spanning21'
        assert old[old.index(marker):]==s[s.index(marker):],label
    new=label.replace('Direct','PackedChord',1);raw=s.encode();(out/(new+'.lean')).write_bytes(raw)
    receipt['files'][new+'.lean']={'bytes':len(raw),'sha256':sha256(raw).hexdigest(),'old_sha256':digest}
assert receipt['files']['PackedChordSegmentCandidate.lean']['bytes']<=524288
(out/'generation.json').write_text(json.dumps(receipt,indent=2)+'\n',encoding='utf-8');print(json.dumps(receipt,indent=2))
