from pathlib import Path
import json,struct,gzip,sys,hashlib
Q=Path(__file__).resolve().parent;N=Q.parent/'native';sys.path.insert(0,str(N))
from reason_codec import trace
from render import table
def main(mode,policy):
 rows,n,ng,h=trace(mode);raw=gzip.decompress((N/(mode+'-topo-order.bin.gz')).read_bytes());view=memoryview(raw);at=0
 words=[];out=[];hist=[]
 while at<len(raw):
  m=int.from_bytes(view[at:at+2],'little');at+=2;hs=struct.unpack_from('<'+'H'*m,view,at);at+=2*m
  cl=set(rows[hs[-1]]);rank=[]
  for j in reversed(hs[:-1]):
   p=[x for x in rows[j] if x^1 in cl];assert len(p)==1;p=p[0]
   assert len(rows[j])==len(set(x//2 for x in rows[j]))
   idx=sorted(rows[j]).index(p);rank.append(idx);cl=(cl|set(rows[j]))-{p,p^1}
  assert cl==set(rows[n+len(words)]);w=1
  for v in reversed(rank):w=((w<<2)+v) if v<3 else ((w<<7)+((v-3)<<2)+3)
  z=w
  for v in rank:
   s=z&3;r=s if s<3 else 3+((z>>2)&31);assert r==v;z>>=2 if s<3 else 7
  assert z==1;words.append(w);hist+=rank
 d=Q/('cheap-'+mode+'-'+policy);d.mkdir(exist_ok=True);t='import Init\nnamespace W386Pivots\n'+table('pivotRank',words)+'end W386Pivots\n';(d/'Pivots.lean').write_text(t)
 cache=Q/('cache-'+mode+'-'+policy);m=json.loads((cache/'manifest.json').read_text())
 src='''import CheapResolution
import Pivots
import Reasons
import CacheData
import Basis
namespace W386CheapGround
open W386Resolution
def ctx : Input := ⟨'''+str(n)+''',W386Basis.base,fun i => (W386Reasons.reasonLocal i).reverse⟩
def good (i : Nat) := W386Cheap.checked ctx W386Pivots.pivotRankRead W386Sparse.saved '''+str(m['depth'])+''' i
end W386CheapGround
''';(d/'Ground.lean').write_text(src)
 rec={'mode':mode,'policy':policy,'learned':len(words),'hints_without_terminal':len(hist),'pivot_table_bytes':len(t.encode()),'pivot_source_sha256':hashlib.sha256(t.encode()).hexdigest(),'all_rows_rebuilt':True,'heaviest':m['heavy'][:3]}
 (d/'manifest.json').write_text(json.dumps(rec,indent=2)+'\n');print(rec,flush=True)
if __name__=='__main__':main(*sys.argv[1:])

