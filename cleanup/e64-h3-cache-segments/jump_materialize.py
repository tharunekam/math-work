"""Integrate a one-sided certified chord-run sweep with the exact H3 statement.
The generator and source are research candidates until pinned Lean verification.
"""
from pathlib import Path
from hashlib import sha256
import sys,json
src=Path(sys.argv[1]);fragment=Path(sys.argv[2]);out=Path(sys.argv[3]);raw=src.read_bytes()
assert sha256(raw).hexdigest()=='650ecd83f0998d553dd55e851955b0e270a394711f6bf166b02dd85669aa3ab8'
s=raw.decode().replace('/-! A four- or eight-cycle in graphs of order three through twelve with at most two marked vertices. -/', '/-! A spanning-path obstruction using a one-sided certified chord-run endpoint sweep. -/', 1); suffix_mark='namespace W402.LongestPath.Fixed.LocalCertificate.ForcedWire.Spanning21'; suffix=s[s.index(suffix_mark):]
insert='end W402.EndpointMasks\n\nnamespace W402.LongestPath\nopen SimpleGraph\n\ndef Diagram.exposes'
assert s.count(insert)==1
s=s.replace(insert,'end W402.EndpointMasks\n\n'+fragment.read_bytes().decode('utf-8')+'\nnamespace W402.LongestPath\nopen SimpleGraph\n\ndef Diagram.exposes')
# Only the soundness-facing sweep call sites change. The older exact sweep and
# its equivalence lemmas remain available, but no longer run on this H3 tape.
for old,new,count in [
 ('W402.EndpointMasks.sweepAll d.neighbors','W402.EndpointMasks.jumpSweepAll d.neighbors',1),
 ('W402.EndpointMasks.sweepAll d.cachedNeighbors','W402.EndpointMasks.jumpSweepAll d.cachedNeighbors',2),
 ('W402.EndpointMasks.sweepAll_hit d.neighbors','W402.EndpointMasks.jumpSweepAll_hit d.neighbors',2),
]:
 assert s.count(old)==count,(old,s.count(old));s=s.replace(old,new)
a=s.index('def PackedBoard.bitSurvivors');b=s.index('\nend W402.LongestPath',a)
s=s[:a]+'''def PackedBoard.bitSurvivors (b : PackedBoard) (order : Nat) (u : Fin b.size) (flag : Nat → Bool) : Nat :=
  b.diagram.cachedSurvivors order u flag

theorem PackedBoard.bitSurvivors_eq (b : PackedBoard) (order : Nat) (u : Fin b.size) (flag : Nat → Bool) :
    b.bitSurvivors order u flag = b.diagram.cachedSurvivors order u flag := rfl
'''+s[b:]
a=s.index('/-- Packed row sweep for the capacity checks');b=s.index('\ndef certify',a)
s=s[:a]+'''/-- The capacity test uses the same certified witness sweep as the coverage theorem. -/
private def packedUpperRow (b : PackedBoard) (u : Fin b.diagram.size) : Finset (Fin b.diagram.size) :=
  upperRow b.diagram b.diagram.markSet u

private theorem packedUpperRow_eq (b : PackedBoard) (u : Fin b.diagram.size) :
    packedUpperRow b u = upperRow b.diagram b.diagram.markSet u := rfl
'''+s[b:]
# Preserve all 497447 bits of the original tape, original cache witnesses and
# the entire final theorem verbatim. Do not change a checker flag or use native_decide.
assert s[s.index(suffix_mark):]==suffix
if '/-!' not in s[:s.index('namespace W402.SlotMemo')]:
 s=s.replace('namespace W402.SlotMemo','/-! A spanning-path obstruction using a one-sided certified chord-run endpoint sweep. -/\n\nnamespace W402.SlotMemo',1)
out.mkdir(parents=True,exist_ok=True);candidate=s.encode();(out/'JumpCandidate.lean').write_bytes(candidate)
prefix=s[:s.index(suffix_mark)]
audit='\n#print axioms W402.EndpointMasks.jumpSweepAll_hit\n#print axioms W402.LongestPath.Diagram.expansion_covers\n#print axioms W402.LongestPath.Fixed.LocalCertificate.Capacity.actual_in_upper\n#print axioms W402.LongestPath.Fixed.LocalCertificate.ForcedWire.Tape.excludes\n#print axioms W402.LongestPath.Fixed.LocalCertificate.ForcedWire.three_marks_check\n'
(out/'JumpPrefixDiagnostic.lean').write_bytes((prefix+audit).encode('utf-8'))
report={'scope':'Source generation only; new Lean acceptance not established','base_sha256':sha256(raw).hexdigest(),'fragment_sha256':sha256(fragment.read_bytes()).hexdigest(),'candidate_bytes':len(candidate),'candidate_sha256':sha256(candidate).hexdigest(),'prefix_sha256':sha256((out/'JumpPrefixDiagnostic.lean').read_bytes()).hexdigest(),'certificate_and_theorem_suffix_sha256':sha256(suffix.encode()).hexdigest(),'within_size_limit':len(candidate)<=524288,'exit_status':0}
assert report['within_size_limit'];print(json.dumps(report,indent=2))
