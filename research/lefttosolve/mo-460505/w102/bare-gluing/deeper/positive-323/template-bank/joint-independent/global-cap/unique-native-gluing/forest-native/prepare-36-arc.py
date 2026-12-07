"""Construct the pinned 36-domain arc-consistency input from verified finite certificates.

Usage: python3 prepare-36-arc.py rows.bin clauses-206.json prior-clauses.json native412-packed.json c25 c25/absolute-signed-638208.json clauses.tsv forbidden.tsv
"""
import sys,hashlib,json,zlib,base64
from pathlib import Path
from struct import Struct
from importlib.util import spec_from_file_location,module_from_spec
spec=spec_from_file_location('projection',Path(__file__).with_name('project-25011-native.py'))
mod=module_from_spec(spec);spec.loader.exec_module(mod)
bank,triangle,prior,derived,shards,mask,clauses,forbid=sys.argv[1:]
R=Path(bank).read_bytes();assert mod.hash(R)=='1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5'
t=mod.load(triangle);base,marks=mod.native_base(t);p=mod.load(prior);v=mod.load(derived);bits=mod.decomp(mod.load(mask)['bitmask_zlib_base64']);assert mod.hash(bits)=='0f6e4906d2b0864c35d95f556b7b3e3f78f98ac56cde728d8d2d8940d532dc70'
d=mod.decomp(v['binary_zlib_base64']);assert mod.hash(d)=='e964edbabc5792a5e409cd24b632e691d1300da589ee85300a9b26e05511b8b2'
allC=set();supplements=[[(112,1148),(1040,135)],[(112,1583),(281,1385),(997,0),(1045,0),(1297,33)],[(109,299),(415,0),(928,0),(1224,0)]]
def record(s):
    C=tuple(sorted(set(s)-base));assert C;allC.add(C)
for k in ['older_8453','physical_471','carrier_184']:
    for c in p[k]:record(c)
for c in t['records']:record(c['cells'])
for row in json.loads(d):record(row[:2])
H=hashlib.sha256();q=0
for path in sorted(Path(shards).glob('physical-*.json')):
    j=mod.load(path);data=mod.decomp(j['zlib_base64']);assert j['first_record']==q and mod.hash(data)==j['raw_sha256'];H.update(data)
    for a,b,*_ in Struct('<3I12H').iter_unpack(data):record([a,b]);q+=1
    assert j['past_last_record']==q
assert q==25011 and H.hexdigest()=='27157fc879d38c776544016a6f991e6e6ee6826bd626cfc6b0f18a0228df8d1d'
for c in supplements:record([mod.cell(d,t) for d,t in c])
fixed=set()
for s,i,*r in Struct('<BH'+'HH'*13).iter_unpack(R):
    for d,t in zip(r[::2],r[1::2]):
        k=mod.cell(d,t)
        if (bits[k//8]>>(k%8))&1:fixed.add(k)
# This newly excluded native family is independently certified by the two-junction root.
fixed.add(mod.cell(112,1708))
Path(clauses).write_text(''.join(str(len(c))+' '+' '.join(map(str,c))+'\n' for c in sorted(allC)))
Path(forbid).write_text(''.join('1 '+str(k)+'\n' for k in sorted(fixed)))
print('canonical clauses',len(allC),'native-unary',len(fixed),'clauses sha256',mod.hash(Path(clauses).read_bytes()),'unary sha256',mod.hash(Path(forbid).read_bytes()))
