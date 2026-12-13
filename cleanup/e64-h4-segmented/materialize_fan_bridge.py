from pathlib import Path
from hashlib import sha256
import sys
r=Path(sys.argv[1]); a=Path(sys.argv[2])
raw=(r/'DirectBridgeDiagnostic.lean').read_bytes()
assert sha256(raw).hexdigest()=='bd5ee908e57eddfeeb2a80352267bfb20e966e19d0487c752222268e60574925'
s=raw.decode()
patch=(a/'FanBridge.leanpart').read_text(encoding='utf8')
i=s.index('def routeHits (neighbors : Nat → List Nat)')
j=s.index('def sweepHinted (neighbors : Nat → List Nat)',i)
s=(s[:i]+patch+s[j:]).replace('#print axioms W402.EndpointMasks.rankRoute_hit','#print axioms W402.EndpointMasks.rankFan_hit')
b=s.encode();assert sha256(b).hexdigest()=='808402581df66abc55828f0d1e114532747e90ff96228a5573936c919957981b',sha256(b).hexdigest()
(r/'FanBridgeDiagnostic.lean').write_bytes(b)
print('FanBridgeDiagnostic.lean',len(b),sha256(b).hexdigest())
