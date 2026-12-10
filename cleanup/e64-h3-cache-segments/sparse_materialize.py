"""Replace only neighbor enumeration in the two existing packed sweeps."""
from pathlib import Path
import hashlib,sys,json
D=Path(__file__).parent
source=Path(sys.argv[1]); out=Path(sys.argv[2]); raw=source.read_bytes()
assert hashlib.sha256(raw).hexdigest()=='264499b9515c340ec5512a1e8881cf30ca3d1fc4b6a9808ce6569b6dd7e1abc5'
s=raw.decode(); lemma=(D/'sparse-neighbors.lean').read_text(); marker='def PackedBoard.bitSurvivors (b : PackedBoard)'
assert s.count(marker)==1
s=s.replace(marker,lemma+marker,1)
a='W402.EndpointMasks.sweepRowsAll b.diagram.cachedNeighbors b.rowBits b.size u'; assert s.count(a)==1
s=s.replace(a,'W402.EndpointMasks.sweepRowsAll b.sparseNeighbors b.rowBits b.size u',1)
a='  apply W402.EndpointMasks.sweepRowsAll_eq\n  intro v t\n'; assert s.count(a)==1
s=s.replace(a,'  unfold PackedBoard.bitSurvivors\n  rw [b.sparseNeighbors_eq]\n'+a,1)
a='W402.EndpointMasks.sweepRowsAll b.diagram.cachedNeighbors b.rowBits b.diagram.size u.val';assert s.count(a)==1
s=s.replace(a,'W402.EndpointMasks.sweepRowsAll b.sparseNeighbors b.rowBits b.diagram.size u.val',1)
a='    packedUpperRow b u = upperRow b.diagram b.diagram.markSet u := by\n';assert s.count(a)==1
s=s.replace(a,a+'  unfold packedUpperRow\n  rw [b.sparseNeighbors_eq]\n',1)
assert s.split('namespace W402.LongestPath.Fixed.LocalCertificate.ForcedWire.Spanning21',1)[1]==raw.decode().split('namespace W402.LongestPath.Fixed.LocalCertificate.ForcedWire.Spanning21',1)[1]
assert s.split('theorem OMA.solution',1)[1]==raw.decode().split('theorem OMA.solution',1)[1]
new=s.encode(); assert len(new)<=524288;out.write_bytes(new)
print(json.dumps({'source_sha256':hashlib.sha256(raw).hexdigest(),'candidate_sha256':hashlib.sha256(new).hexdigest(),'bytes':len(new),'certificate_and_theorem_suffix_unchanged':True,'scope':'Unverified Lean candidate; no kernel or stock acceptance','exit_status':0},indent=2))
