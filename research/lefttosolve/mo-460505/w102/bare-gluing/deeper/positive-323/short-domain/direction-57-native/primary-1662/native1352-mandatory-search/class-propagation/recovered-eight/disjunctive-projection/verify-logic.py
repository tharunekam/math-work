"""Cold verify all bare-clause memberships and all 15 geometric alternatives."""
import sys,json,zlib,struct,base64,hashlib,itertools,urllib.request,concurrent.futures
from pathlib import Path
from importlib.machinery import SourceFileLoader
base=Path(__file__).resolve().parent
g=SourceFileLoader('geometry',str(base/'project-boundary.py')).load_module()
sha=g.digest
def unpack(d,field='records_zlib_base64'):
 x=zlib.decompress(base64.b64decode(d[field]));assert sha(x)==d['records_sha256'];return json.loads(x)
def file(n): return json.loads((base/n).read_bytes())
index=file('input-clause-files.json')
d=file('logic-qualified.json');rows=unpack(d); wanted={tuple(w[3]) for r in rows for w in r['proofs'] if w[1]=='clause'}
assert len(rows)==103 and len(wanted)==115
points=file('15-native-boundary.json');rbank={r['id']:dict(r['cells']) for r in points['alternatives']};fixed=dict(points['condition']['cells'])
orig=dict(tuple(map(int,l.split())) for l in (base.parent/'classes'/'bare.txt').read_bytes().splitlines())
inputs={k:(index[k]['commit'],index[k]['path']) for k in ('old','p0','p2')}
for k in ['53fde84a64f9a1af057a08742e2c6b34f0371fd9','4fc174230852dc9c4e5caef9600d30b2650b5977']:inputs[k]=(k,index[k])
prefix='research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-57-native/primary-1662/native1352-mandatory-search/class-propagation/'
inputs.update({'2424':('613590835150959fe17abf3d4b53145b5a897ae2',prefix+'bare-signed-replay/bare-pairs-2424.json'),'5035':('e7cceba700b9b7d0746f49a1009e6e3af5a7da68',prefix+'bare-signed-replay/bare-wave34-fresh.json'),'8621':('09871f60f2b5f2e0b84ec34e3b6640d8cc28e5d4',prefix+'remaining-forty/bare-pairs-8621.json')})
def read_item(ab):
 key,(pin,path)=ab;cache=base/('clause-'+key+'.cache')
 if not cache.exists(): cache.write_bytes(urllib.request.urlopen('https://raw.githubusercontent.com/tharunekam/math-work/'+pin+'/'+path,timeout=120).read())
 b=cache.read_bytes()
 if key in ['old','p0','p2']:assert sha(b)==index[key]['sha256']
 return key,json.loads(b)
def nums(enc):
 raw=base64.b64decode(enc);n=shift=0
 for b in raw:
  n|=(b&127)<<shift
  if b<128:yield n;n=shift=0
  else:shift+=7
 assert shift==0
found={};sources={}
def check(k,t,row):
 t=tuple(sorted(t))
 if t in wanted:found[t]=[k,row]
with concurrent.futures.ThreadPoolExecutor(4) as pool:
 for key,doc in pool.map(read_item,inputs.items()):
  if key=='old':
   it=iter(nums(doc['packed_base64']));n=next(it);alpha=list(itertools.accumulate(next(it) for _ in range(n)));old=[]
   for ix,ln in enumerate(it):
    cnt=next(it);prefix=old[:ln];z=prefix[-1] if prefix else 0
    for i in range(cnt):z+=next(it);prefix.append(z)
    old=prefix;check(key,[alpha[j] for j in old],ix)
  elif key=='p0':
   a=0;it=iter(nums(doc['packed_base64']));ix=0
   for da in it:
    a+=da;b=0
    for i in range(next(it)):b+=next(it);check(key,[a,b],ix);ix+=1
   assert ix==320158
  elif key=='p2':
   a=b=0;it=iter(nums(doc['leb128_base64']));ix=0
   for da in it:a+=da;b=(0 if da else b)+next(it);check(key,[a,b],ix);ix+=1
   assert ix==97726
  elif key.startswith('53fd'):
   for ix,r in enumerate(doc['proofs']):check(key,r['signed'],ix)
  elif key.startswith('4fc1'):
   for ix,r in enumerate(doc['signed']):check(key,r,ix)
  else:
   raw=zlib.decompress(base64.b64decode(doc['proof_zlib_base64']));assert sha(raw)==doc['proof_sha256']
   for ix,r in enumerate(json.loads(raw)):check(key,r['keys'],ix)
assert set(found)==wanted,(len(found),len(wanted),wanted-set(found))
reasons={}
for r in rows:
 k=r['key']; a,t=divmod(k,2187);orient=r['arms'];supp=r['support']
 axes=[a] if not t else sorted({g.rep[a],g.rep[g.add(a,t)],g.rep[g.add(a,g.neg[t])]});assert axes==orient
 assert set(supp)==(set(axes)|({g.rep[t]} if t else set()))
 assert {v[0] for v in r['proofs']}==set(rbank) and len(r['proofs'])==15
 for j,kind,*args in r['proofs']:
  M=rbank[j];known=g.signed_families(dict(orig,**{}).items())|g.signed_families(fixed.items())|g.signed_families(M.items())
  if kind=='clause':
   ordinal,lits=args; assert tuple(lits) in found and k in lits and (set(lits)-{k})<=known
  elif kind=='signed':
   p,s=args; assert p in orient and M[p]==s!=t
  elif kind=='forced-host':
   q,p=args;assert t and q in supp and q in M and p in orient and M.get(p)!=t
  elif kind=='cap':
   x,y=args; assert t==0 and x!=y and any(m.get(x)==0 for m in [orig,fixed,M]) and any(m.get(y)==0 for m in [orig,fixed,M]) and a in (g.rep[g.add(x,y)],g.rep[g.add(x,g.neg[y])])
  else: raise ValueError(kind)
  reasons[kind]=reasons.get(kind,0)+1
print(json.dumps(dict(complete=True,all_103_cases=len(rows),found_distinct_pinned_clauses=len(found),alternative_checks=sum(reasons.values()),reasons=reasons,ordered_proof_sha256=d['records_sha256'],authenticated_inputs=len(inputs)),sort_keys=True))
(base/'clause-references.json').write_text(json.dumps({'inputs':inputs,'evidence':[{'keys':k,'source':v[0],'zero_based_index':v[1]} for k,v in sorted(found.items())]},separators=(',',':'))+'\n')
