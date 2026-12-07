"""Cross the two remaining D57 donors after the 38 cross-plane signed obstructions."""
from importlib.machinery import SourceFileLoader
from itertools import combinations
from pathlib import Path
import runpy
g=SourceFileLoader('g','strip-native-holes.py').load_module();u=g.P
s=Path('/tmp/w102-shortdomain-dec07/disjunction/host-supply/global-native-final/projected.json')
q=u.read(s);l=u.read('two-native-34-physical.json');o=u.read('d57-both-physical-native-masks.json');globaldoc=u.read('absolute-665610-and-native-59325.json')
lookup=lambda a:u.raw(a,'bitmask_zlib_base64','bitmask_sha256')
c0,cl,cr,b=map(lookup,(o,l,q,globaldoc));c=bytes(x|y|(a&b)for x,y,a,b in zip(c0,b,cl,cr))
new=[]
for i,(a,z) in enumerate(zip(c0,c)):
    v=a^z
    while v:
        y=v&-v;k=i*8+y.bit_length()-1;v^=y
        if k//2187==min(u.arms(k)):new.append(k)
assert u.pop(c)-u.pop(c0)==sum(len(u.arms(k))for k in new)
ids=u.raw(globaldoc,'native_zlib_base64','native_sha256');all_ids={(m,i)for m in range(36)for i in range(8192)if ids[m*1024+i//8]&(1<<(i%8))}
U=runpy.run_path('../native1426-current/check-conditional.py')
bank=U['read_bank'](u.read('../native1426-current/inputs/bank.json'),all_ids)
pairs={(944359,2029536),(861356,991939),(230551,861356)}
hits=[]
for (m,i),keys in bank.items():
    bad=set(combinations(sorted(keys),2))&pairs
    if bad:hits.append([m,i,sorted(bad)])
u.save('d57-cross-plane-conditional-update.json',dict(scope='Rooted specimen 323, conditional on D1297=57',prior=o['bitmask_sha256'],source_1352=q['bitmask_sha256'],source_1426=l['bitmask_sha256'],bare=globaldoc['bitmask_sha256'],new_signed_families=new,signed_cells=u.pop(c),bitmask_sha256=u.sha(c),bitmask_zlib_base64=u.pack(c),bare_pairs=sorted(pairs),native_59325_direct_hits=hits))
print('D57',len(new),u.pop(c),u.sha(c),'three-binary hits',hits)
