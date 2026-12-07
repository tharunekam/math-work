from pathlib import Path
import json,hashlib
import sys
core=Path(__file__).resolve().parent
raw=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else core/'first-55-data'
def get(file):return json.loads(file.read_text())
def meta(file):
 b=file.read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
TOP=1193057645241
def scan(z,a,total=595518):
 at=max(0,a)
 for lo,hi,v,d,ok in z:
  assert lo==at and hi>=lo
  if ok:assert v*100000>TOP
  at=hi
 assert at==total
def overlay(before,subs):
 k=0
 for a,b in before:
  x=a
  while x<b:
   p=subs[k];assert p['lo']==x and x<p['hi']<=b;x=p['hi'];k+=1
 assert k==len(subs)
counts={58:27,60:428,62:1563,64:5071,66:3682,68:776,70:67,74:378,76:15}
cases={}
for L,number in counts.items():
 v=get(raw/f'55-{L}.json');w,h,r=v['w'],v['h'],v['rr']
 assert w['n']==h['N']==r['n']==55 and r['L']==w['L']==h['L']==L and h['upper']==TOP
 lo=min(a['rawMinimum'] for a in w['failures']);assert lo==h['minRaw'];scan(h['cells'],lo)
 if 'du' in v:
  d=v['du'];overlay([(e[0],e[1]) for e in h['cells'] if not e[4]],d['additional'])
  unresolved=[x for x in d['additional'] if x['kind']=='open']
  assert len(r['tests'])==len(unresolved)
  for t,b in zip(r['tests'],unresolved):assert t[0]==b['lo'] and t[1]==-b['hi'] and t[2]==-b['gm']
 else:assert all(q[0]<=r['upperRaw'] for q in r['needed'])
 assert not r['limited'] and len(r['rows'])==r['leaves']==number
 perms=set()
 for sparse in r['rows']:
  p=list(range(55))
  for i,j in sparse:p[i]=j
  assert p[0]==0 and sorted(p)==list(range(55)) and sum((i-j)**2 for i,j in enumerate(p))==L
  key=tuple(p);assert key not in perms;perms.add(key)
 cases[L]={'rawMinimum':lo,'permutations':number,'states':r['stats']['states'],'transitions':r['stats']['transitions'],'visitedPrefixes':r['nodes']}
groups=[('586062',[58,60,62]),('646668',[64,66,68]),('70',[70]),('74',[74]),('76',[76])]
survivors=[]
for tag,energies in groups:
 v=get(raw/f'55-{tag}-planes.json');f=[];seen=set()
 for L in energies:f.extend((L,p) for p in get(raw/f'55-{L}.json')['rr']['rows'])
 assert not v['active'] and v['rows']==len(f)
 for p in v['proofs']:
  assert p['id'] in p['covered'] and p['anchor']==f[p['id']][1] and p['L']==f[p['id']][0]
  assert int(p['minimumSlackBillionths'])>0
  for j in p['covered']:assert 0<=j<len(f) and j not in seen;seen.add(j)
 assert len(seen)==len(f)
 survivors.append({'energy':energies,'rows':len(f),'planes':len(v['proofs']),'slackFloorBillionths':min(int(p['minimumSlackBillionths']) for p in v['proofs'])})
coarse=get(raw/'55-coarse.json');assert len(coarse)==27 and all(r[0]==55 and r[1]==2*i+2 and r[2]>0 for i,r in enumerate(coarse))
other=get(raw/'55-other-lower.json');allE={x[1] for x in coarse}|set(counts)
for L,v in other.items():
 L=int(L);assert L==v['L']
 if not v.get('local',False):
  scan(v['cells'],v['rawFloor']);assert all(c[4] for c in v['cells'])
 allE.add(L)
large=get(core/'order-55-high-first.json')
for L,v in large['rows'].items():
 L=int(L);assert L==v['L'] and v['N']==55 and v['joined'] and v['upper']==TOP
 scan(v['cells'],0);assert all(z[4] for z in v['cells']);allE.add(L)
tail=get(raw/'55-tail-lattice.json');assert [v['L'] for v in tail]==[160,162]
for v in tail:assert round(v['adjustedLower']*1e7)*100000>TOP;allE.add(v['L'])
assert sorted(allE)==list(range(2,164,2)) and 164000>=54*55**2
reflected=get(raw/'55-static-reflection.json');capacity=get(raw/'55-static-capacity.json')
assert reflected['interval']==['.054','.126'] and capacity['staticFrom']=='.126'
norm=get(raw/'natural-55-57.json')[0];assert norm['n']==55
out={'order':55,'naturalPermanent':norm['permanent'],'naturalNormalizedUpperTrillionths':str(TOP),'energy':{'first':2,'last':162,'evenLatticePoints':len(allE),'continuousFrom':'.054'},'smallestCoarseSlackMillionths':min(v[2] for v in coarse),'residuals':cases,'groupCover':survivors,'explicitRows':sum(counts.values()),'totalVerifiedPlanes':sum(v['planes'] for v in survivors),'tail':tail,'blockEndpoint':reflected['interval'],'staticFrom':capacity['staticFrom'],'inputReceipts':{v.name:meta(v) for v in sorted(raw.iterdir()) if v.is_file() and v.name.endswith('.json')}}
print(json.dumps(out,indent=2))
