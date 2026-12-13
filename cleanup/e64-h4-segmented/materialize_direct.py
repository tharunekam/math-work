from pathlib import Path
from hashlib import sha256
import gzip, sys
r=Path(sys.argv[1]); raw=(r/'HintedP16.lean').read_bytes()
assert sha256(raw).hexdigest()=='63666b65a1e9d1e589955e5cf58d234ce0e3c00250ff25ef97c068f191f6e2f3'
patch=(r/'Direct16Patch.gz').read_bytes()
assert sha256(patch).hexdigest()=='55cedd44a1e05edc51833a9d375d0f11648c0cb16b1482575263278ec83deed6'
s=raw.decode(); p=gzip.decompress(patch).decode(); marker='namespace W402.LongestPath.Fixed.BlockPlanData\nprivate def routePage16'; i=p.index(marker)
bridge,route=p[:i],p[i:]
a=s.index('namespace W402.EndpointMasks\n\n/-- The mask only'); b=s.index('namespace W402.LongestPath\nopen SimpleGraph',a)
rest=s[b:].replace('(hint : Nat → Nat)', '(hint : Nat → List (Nat × Nat))').replace('(hint : Nat)', '(hint : List (Nat × Nat))')
c=rest.index('namespace W402.LongestPath.Fixed.BlockPlanData\nprivate def hintPage16');d=rest.index('\nnamespace W402.LongestPath.Fixed.BlockPlanData\nopen W402.LongestPath',c)
full=s[:a]+bridge+rest[:c]+route+rest[d:]
cut=full.index('namespace W402.LongestPath.Fixed.P16',a)
diag=full[:cut]+'''\n#print axioms W402.EndpointMasks.rankRoute_hit
#print axioms W402.EndpointMasks.routeHits_hit
#print axioms W402.EndpointMasks.sweepHinted_hit
#print axioms W402.EndpointMasks.sweepRowsHinted_eq
#print axioms W402.LongestPath.PackedBoard.hinted_covers
#print axioms W402.LongestPath.Fixed.split_shape_hinted
'''
for name,src,digest in [('DirectP16.lean',full,'f3c79cd4d80e3c57fa7420928f08d4261f5001fe45d0ee6ff137d0ef837aa373'),('DirectBridgeDiagnostic.lean',diag,'bd5ee908e57eddfeeb2a80352267bfb20e966e19d0487c752222268e60574925')]:
    data=src.encode('utf-8'); assert sha256(data).hexdigest()==digest,(name,sha256(data).hexdigest())
    (r/name).write_bytes(data); print(name,digest,len(data))
