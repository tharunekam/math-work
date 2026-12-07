"""Reconstruct the original class labels, fixed-plane signs and native models from immutable inputs."""
import argparse
import array
import base64
import concurrent.futures
import hashlib
import json
import struct
import sys
import urllib.request
import zlib
from pathlib import Path

def sha(b): return hashlib.sha256(b).hexdigest()
def variables(b):
    v=n=0
    for x in b:
        v+=(x&127)<<n
        if x&128: n+=7
        else: yield v;v=n=0
    assert v==n==0

def flip(x):
    ans=0
    for i in range(7):
        x,a=divmod(x,3);ans+=(-a%3)*3**i
    return ans
def plus(x,y):
    ans=0
    for i in range(7):
        x,a=divmod(x,3);y,b=divmod(y,3);ans+=((a+b)%3)*3**i
    return ans
def raw(pin,name):
    return urllib.request.urlopen('https://raw.githubusercontent.com/tharunekam/math-work/'+pin+'/'+name,timeout=90).read()
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('repo',type=Path);ap.add_argument('output',type=Path)
args=ap.parse_args();out=args.output;out.mkdir(exist_ok=True,parents=True)
z='research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/'
domain=z+'short-domain/direction-57-native/primary-1662/native1352-mandatory-search/'
forest=z+'template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/'
def get(pin,file):
    p=args.repo/file
    if p.is_file():return json.loads(p.read_bytes())
    return json.loads(raw(pin,file))
def write(name,b,d):
    assert sha(b)==d,name
    (out/name).write_bytes(b)
manifest=get('d6251ffecd94f019b9adf77e07b5fc4aeaef88a6',forest+'bare-incidence-classes/manifest.json')
if not (out/'classes.u32').exists():
    labels=array.array('I',range(manifest['physical_incidences']))
    def fetch(item):
        data=get(item['commit'],forest+'bare-incidence-classes/'+item['file'])
        content=next(v for k,v in data.items() if 'base64' in k)
        c=base64.b64decode(content);assert sha(c)==item['compressed_sha256']
        b=zlib.decompress(c);assert sha(b)==item['uncompressed_sha256']
        return item,b
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        for item,b in pool.map(fetch,manifest['shards']):
            r=iter(variables(b));base=0
            for dx in r:
                base+=dx;v=base
                for _ in range(next(r)):v+=next(r);labels[v]=base
    if sys.byteorder!='little':labels.byteswap()
    write('classes.u32',labels.tobytes(),manifest['labels_u32le_sha256'])
N=2187; F=3481
flags=bytearray(N*F)
for i in [0,1150,2300,3450]:
    j=get('fa5b33f83da7cd8250a84dfb9d9b076b8d3c960b',z+'short-domain/bare-physical-flags-'+str(i)+'.json')
    b=zlib.decompress(base64.b64decode(j['flags_zlib_base64']));assert sha(b)==j['sha256']
    flags[i*N:i*N+len(b)]=b
assert sha(flags)==j['full_sha256']
j=get('4ce5ffc4c6e7b5269cca275a7d357322a0951f54',z+'nonvector-plane-1/conditional-39/native-host-check/marked-635162/bare-physical-class-4586-overlay.json')
for i in j['new_exterior_indices']:assert flags[i]!=1;flags[i]=2
j=get('c40f14dfc0a58461704dccf2946a32f274041a2a',forest+'root-861356/global-membership-1352.json')
for field,t in [('new_interior',1),('new_exterior',2)]:
    v=j[field];bb=zlib.decompress(base64.b64decode(v['zlib_base64']));assert sha(bb)==v['raw_sha256']
    i=0
    for dx in variables(bb):
        i+=dx;assert flags[i] in (0,t);flags[i]=t
write('physical.u8',flags,j['complete_status_sha256'])
j=get('29404cd6ed5e1e34980068ddb9c6af26f12ac82e',forest+'native-59984-physical.json')
b=zlib.decompress(base64.b64decode(j['grouped_zlib_base64']));assert sha(b)==j['grouped_sha256'];pos=0;rows={}
for s in range(36):
    u,ng=struct.unpack_from('<BH',b,pos);pos+=3;assert u==s
    for _ in range(ng):
        *axes,n=struct.unpack_from('<14H',b,pos);pos+=28
        for _ in range(n):
            i,*holes,c=struct.unpack_from('<HBBBI',b,pos);pos+=9
            v=[0]+[flip(axes[h&15]) if h&16 else axes[h] for h in holes]
            cells=[(d,v[(c>>(2*k))&3]) for k,d in enumerate(axes)]
            rows[s,i]=struct.pack('<BH26H',s,i,*(q for xy in cells for q in xy))
write('rows.bin',b''.join(rows[k] for k in sorted(rows)),j['raw_model_sha256'])
spec=get('a6ee9d3fe929d630e71eb7b9293447805d47759f',z+'short-domain/direction-33-native/fixed-host-quotient.json')['catalogue']
D={1:0,2:0}
for tri in spec['specification']:
    tags=[3*sum(v*3**(5-i) for i,v in enumerate(spec['rows'][a]))+(spec['phases'][a]+(u==2))%3 for u,a in enumerate(tri)]
    t=plus(tags[0],plus(tags[1],tags[2]))
    for a in tags:
        for b in tags:
            if a!=b:
                d=plus(a,flip(b)); assert d not in D or D[d]==t;D[d]=t
assert len(D)==218
(out/'bare.txt').write_text(''.join(f'{d} {t}\n' for d,t in sorted(D.items()) if d<flip(d)))
print(json.dumps({f.name:[f.stat().st_size,sha(f.read_bytes())] for f in out.iterdir() if f.name in ('classes.u32','physical.u8','rows.bin','bare.txt')}))
