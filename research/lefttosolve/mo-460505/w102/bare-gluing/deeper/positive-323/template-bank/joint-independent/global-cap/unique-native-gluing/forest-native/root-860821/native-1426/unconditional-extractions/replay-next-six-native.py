from pathlib import Path
import base64,json,zlib,hashlib,runpy,itertools
from collections import defaultdict
h=runpy.run_path(str(Path(__file__).with_name('native-reconcile.py')))
p=h['p'];r=h['read'];bitdoc=h['bitdoc'];add=h['add'];banned=h['banned'];fun=h['func']
def packed(name,d):
 (p/(name+'.json')).write_text(json.dumps(d,separators=(',',':'))+'\n')
def z(a):return base64.b64encode(zlib.compress(a,9)).decode()
base=r('original-native-59493');ids=bitdoc(base,'native_zlib_base64')
alive,bank=h['exact_native']();before=alive.copy()
absolute=bitdoc(r('absolute-signed-665424'),'bitmask_zlib_base64');original=absolute.copy()
clauses=[set(row['assumptions']) for row in r('bare-next-six')['obstructions']]
new=[(s,i,sorted(c)) for s,i in sorted(alive) for c in clauses if c<=bank[s,i]]
assert new==[(21,1299,[2256984,2287602]),(21,1300,[2256984,2287602]),(24,3573,[615531,2191374])]
alive-={(s,i) for s,i,_ in new}
marks={}
by={m:defaultdict(list) for m in range(36)}
for m in range(36):
 domain=[v for (s,i),v in bank.items() if s==m]
 common=[k for k in set.intersection(*domain) if k%2187]
 assert len(common)==1
 marks[m]=set(fun['arms'](*divmod(common[0],2187)))
for (m,i),v in bank.items():
 for k in v:by[m][k].append(i)
waves=[]
while True:
 lost=[]
 for m in range(36):
  for k,idx in by[m].items():
   if banned(absolute,k) or not k%2187 or any((m,i) in alive for i in idx):continue
   d,t=divmod(k,2187);span=set(fun['arms'](d,t))|{fun['representative'](t)}
   shared=span&marks[m]
   if not shared:continue
   assert len(span)==4
   lost.append({'key':k,'axis':d,'signed_total':t,'all_three_arms':add(absolute,k),'support':m,'all_predecessor_carriers':sorted(idx),'compulsory_nonshorts':sorted(shared)})
 deaths=[(m,i,min(k for k in bank[m,i] if banned(absolute,k))) for m,i in sorted(alive) if any(banned(absolute,k) for k in bank[m,i])]
 if not lost and not deaths:break
 waves.append({'newly_unsupported':lost,'killed':deaths});alive-={(s,i) for s,i,k in deaths}
 if not deaths:break
for s,i in before-alive:
 j=s*8192+i;ids[j//8]^=1<<(j%8)
per=[sum(b.bit_count() for b in ids[1024*m:1024*(m+1)]) for m in range(36)]
assert sum(per)==len(alive)
pop=sum(b.bit_count() for b in absolute);sha=h['sha'](absolute)
assert pop-665424==sum(3*len(w['newly_unsupported']) for w in waves)
info={'unconditional_native_predecessor':'dd31776529c54b235f3d7d9ad35bd179bae0b5e8','unconditional_signed_predecessor':'0bd8dee1e4d903ab70041b57881b8dd5aca2766d','physical_obstructions':'b7b1cb8b6155a81c1e66af2116826fb9d5efae8f','independent_original_coordinate_replay':'7d12bdf4d72ba8a96f710061106b3f2cd6b67e0d','first_removed':new,'carrier_waves':waves,'new_original_count':len(alive),'absolute_cells':pop,'absolute_sha256':sha,'native_sha256':h['sha'](ids)}
packed('native-next-six-closure',info)
packed('original-native-'+str(len(alive)),dict(info,scope='Remaining original mandatory native tables in regular rooted specimen 323',native_total=len(alive),per_mark=per,bit_index=base['bit_index'],native_raw_bytes=len(ids),native_zlib_base64=z(ids)))
if absolute!=original:packed('absolute-signed-'+str(pop),dict(info,scope='Every regular translation extension of rooted specimen 323',uncompressed_bytes=len(absolute),bitmask_sha256=sha,bitmask_zlib_base64=z(absolute)))
print(json.dumps(info))

