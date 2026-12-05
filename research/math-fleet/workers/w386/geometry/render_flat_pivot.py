from pathlib import Path
import sys,gzip,struct,json,hashlib
Q=Path(__file__).resolve().parent;N=Q.parent/'native';sys.path.insert(0,str(N))
from reason_codec import trace
def main (mode,target):
 rows,n,_,_=trace(mode)
 raw=memoryview(gzip.decompress((N/(mode+'-topo-order.bin.gz')).read_bytes()));at=0
 for i in range(n,target+1):
  m=int.from_bytes(raw[at:at+2],'little');at+=2;h=list(reversed(struct.unpack_from('<'+'H'*m,raw,at)));at+=2*m
 goal=set(rows[h[0]]);ps=[]
 for j in h[1:]:
  match=[v for v in rows[j] if v^1 in goal];assert len(match)==1;l=match[0];ps.append(l);goal=(goal|set(rows[j]))-{l,l^1}
 assert goal==set(rows[target]);signed=sum(v<<(12*t) for t,v in enumerate(ps));ids=sum(v<<(14*t) for t,v in enumerate(h[1:]))
 head='import FlatBase\nimport FlatPivot\nnamespace W386FlatPivotSample\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
 body='def tokens : Nat → Nat → List Nat\n  | 0, _ => []\n  | n+1, w => (w &&& 16383)::tokens n (w >>> 14)\n'
 exact=f'def hs := tokens {len(h)-1} {hex(ids)}\ndef pv : Nat := {hex(signed)}\n#time theorem numeric : W386Pivot.walk 2304 W386Flat.db pv hs (W386Flat.db {h[0]}) = W386Flat.db {target} := by decide +kernel\n#time theorem previous : (({h[0]}::hs).all (fun i => decide (i<{target})))=true := by decide +kernel\n'
 d=Q/('flat-scalar-'+mode);d.mkdir(exist_ok=True);f=d/('Sample'+str(target)+'.lean');f.write_text(head+body+exact+'end W386FlatPivotSample\n#print axioms W386FlatPivotSample.numeric\n')
 rec=dict(target=target,orig_reasons=len(h),extra_bytes=len(exact),source_sha=hashlib.sha256(f.read_bytes()).hexdigest(),pivots_reconstructed=True);(d/(str(target)+'.json')).write_text(json.dumps(rec,indent=2)+'\n');print(rec,flush=True)
if __name__=='__main__':main(sys.argv[1],int(sys.argv[2]))

