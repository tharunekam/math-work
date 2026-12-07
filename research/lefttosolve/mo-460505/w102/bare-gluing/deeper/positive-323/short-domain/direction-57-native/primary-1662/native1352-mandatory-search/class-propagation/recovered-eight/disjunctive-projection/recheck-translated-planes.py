"""Certify translated plane identities independently of the mark-19 witness choice."""
import base64,json,zlib,itertools,collections
from pathlib import Path
from importlib.machinery import SourceFileLoader
b=Path(__file__).resolve().parent
g=SourceFileLoader('g',str(b/'project-boundary.py')).load_module();N=g.N
f=(b.parent/'classes/physical.u8').read_bytes();assert g.digest(f)=='c3933c886b5a531fe7137cf8297b48a8df62116bb9cd65d4decfd1118bb4c45d'
known=dict(tuple(map(int,l.split())) for l in (b.parent/'classes/bare.txt').read_bytes().splitlines())
known.update(json.loads((b/'15-native-boundary.json').read_bytes())['condition']['cells'])
def mask(p,k):
 v=json.loads((b/p).read_bytes());return zlib.decompress(base64.b64decode(v[k]))
after=mask('wings-qualified.json','mask_zlib_base64')
before=base64.b64decode((b/'1553937.b64').read_bytes())
assert g.digest(after)=='fc6ba975b7cfaf2155174ee6cedd2f903d074f8b4961129f143c322ee028d547' and g.digest(before)=='6418048cb254e94fe14b58559f503a1b0d76f78b4e093121ff32b22599a44e51'
def scan(f):
 groups=collections.defaultdict(list); prov={}; count=0
 for i in range(len(f)//N):
  pos=[j for j,v in enumerate(f[i*N:i*N+N]) if v==1]
  for tri in itertools.combinations(pos,3):
   count+=1
   a,c,d=tri;t=g.add(g.add(a,c),d)
   ax=sorted({g.rep[g.add(x,g.neg[y])] for x,y in itertools.combinations(tri,2)})
   if any(known.get(z)==t for z in ax):continue
   direct=next((z for z in ax if z in known and known[z]!=t),None)
   if direct is None:
    hit=next((z for z in ax if g.masked(after,z*N+t)),None)
    if hit is None:continue
    orig=any(g.masked(before,z*N+t) for z in ax)
   else:hit=direct;orig=True
   for center in tri:
    u,v=sorted(g.add(x,g.neg[center]) for x in tri if x!=center); k=(u,v)
    groups[k].append((i,center)); prov[k]=(hit,t,orig)
 identities={}; possible_edges=0; newmatch=0; repeats=0
 for (u,v),members in groups.items():
  if len(members)<2:continue
  hit,t,orig=prov[(u,v)]
  for (i,x),(j,y) in itertools.combinations(members,2):
   shift=g.add(y,g.neg[x])
   if i==j and shift==0:continue
   if i>j or (i==j and shift>g.neg[shift]):
    i,j=j,i;x,y=y,x;shift=g.neg[shift]
   k=(i,j,shift);possible_edges+=1;newmatch+=int(not orig)
   if k in identities:
    repeats+=1
    if identities[k]['prior_noncollinearity'] or not orig:continue
   identities[k]=dict(source=i,target=j,shift=shift,source_triple=[x,g.add(x,u),g.add(x,v)],signed_noncollinearity=[hit,t],prior_noncollinearity=orig)
 return dict(triple_count=count,positive_triangle_classes=len(groups),matching_records=possible_edges,new_qualified_matches=newmatch,unique_alignments=len(identities)),list(identities.values())
def run():
 stats,edges=scan(f); updated=bytearray(f);conflicts=[]; derived=[];p1_period=[]
 for e in edges:
  i,j,r=e['source'],e['target'],e['shift']
  if i==j==2 and r:p1_period.append(e)
  for x in range(N):
   y=g.add(x,r);a=i*N+x;c=j*N+y
   if f[a] and f[c] and f[a]!=f[c]:conflicts.append([e,a,c,f[a],f[c]]);break
   if f[a] and not f[c]:derived.append([e,a,c,f[a]])
   if f[c] and not f[a]:derived.append([e,c,a,f[c]])
 out=dict(stats=stats,condition='Original native row 7#1352, no second row fixed',edges=edges,conflicts=conflicts,aperiodic_P1_self=p1_period,derived=derived)
 (b/'translated-identity-scan.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
 print(stats,'conflicts',len(conflicts),'periodP1',len(p1_period),'new_flags',len(derived))
run()
