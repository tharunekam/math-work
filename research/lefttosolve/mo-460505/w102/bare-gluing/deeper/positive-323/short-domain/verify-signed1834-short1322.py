"""Independently check the D(1297)=1834 short implication on both possible templates."""
from argparse import ArgumentParser
from base64 import b64decode
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from zlib import decompress
import json
import struct
import subprocess

HERE=Path(__file__).resolve().parent
N=2187

def require(value,label):
    if not value: raise ValueError(label)

def load(path):return json.loads(path.read_bytes())
def add(a,b):
    v,p=0,1
    for _ in range(7):
        v+=((a%3+b%3)%3)*p
        a,b,p=a//3,b//3,p*3
    return v

def neg(d):return add(d,d)
def rep(d):return min(d,neg(d))
def axes(d,t):return tuple(sorted({d,rep(add(d,t)),rep(add(d,neg(t)))}))
def test(bits,d,t):
    q=d*N+t
    return (bits[q//8]>>(q%8))&1

def verify(inputs,work):
    work.mkdir(parents=True,exist_ok=True)
    if inputs is None:
        inputs=work
        subprocess.run(['node',HERE/'reconstruct-1996-incidence-input.mjs',inputs],check=True)
    binary=work/'project-conditional'
    subprocess.run(['g++','-O2','-std=c++17',HERE/'project-1996-conditional-pencils.cpp','-o',binary],check=True)
    cert=load(HERE/'signed1834-forces-short1322.json')
    previous=load(HERE/'vector-1297-1834-shared-pencil-mask.json')
    models=[m for m in load(HERE/'vector-1297-rare-models.json') if m['t']==1834]
    require(sorted(x['template'] for x in models)==[1857,1861],'complete rare alternatives')
    mask=load(HERE/'absolute-signed-623903.json')
    absolute=decompress(b64decode(mask['bitmask_zlib_base64'],validate=True))
    require(sha256(absolute).hexdigest()==cert['absolute_sha256'],'absolute signed input')
    raw=struct.unpack('<2187h',(inputs/'geometry.bin').read_bytes()[:2*N])
    trials=[]
    for m in models:
        sig=m['template']; original=next(r for r in previous['models'] if r['model']==sig)
        need_table=original['active_table']
        require(m['table']==need_table,'host table')
        tbl=work/'template.tsv';tbl.write_text(''.join(f'{d} {t}\n' for d,t in need_table))
        subprocess.run([binary,inputs/'geometry.bin',inputs/'labels.bin',inputs/'flags.bin',inputs/'raw-mask-baseline.bin',work,tbl],stdout=subprocess.DEVNULL,check=True)
        fl=(work/'model-conditional-projected-flags.bin').read_bytes()
        prior=(work/'model-conditional-forbidden-sums.bin').read_bytes()
        require(sha256(fl).hexdigest()==original['physical_flags_sha256'],'model physical incidences')
        require(sha256(prior).hexdigest()==original['model_mask_sha256'],'model signed exclusions')
        f=99
        require(all(fl[f*N+p]==1 for p in [0,459,809,2092]) and fl[f*N+1876]==2,'five physical literals')
        cycle=[459,2092,809]
        require([add(p,1876) for p in cycle]==cycle[1:]+cycle[:1],'translation cycle')
        require(add(0,1876)==1876 and add(459,add(809,2092))==0 and rep(1876)==1322,'physical signed short')
        D=list(raw)
        for d,t in m['table']:D[d]=D[neg(d)]=t
        require({d for d in range(1,N) if d==rep(d) and D[d]==0}=={1,129,1285,1359,1343},'other five shorts')
        trials.append((D,prior))
    r=1322
    cap=sorted({rep(add(r,s)) for d in [1,129,1285,1359,1343] for s in [d,neg(d)]})
    require(cap==cert['cap_nonshort'],'projective short cap')
    families={}
    def mark(d,t,why):
        A=axes(d,t)
        require(t==0 or len(A)==3,'valid long axes')
        families[(A,t)]=why
    for t in range(1,N):
        if rep(t)!=r:mark(r,t,'axis')
    for d in range(1,N):
        if d==rep(d) and d!=r:
            mark(d,r,'hole')
            mark(d,neg(r),'hole')
    for d in cap:mark(d,0,'cap')
    counts=[{},{}];any_counts={};out=bytearray(len(absolute))
    for (A,t),why in families.items():
        allowed=[]
        for j,(D,prior) in enumerate(trials):
            ok=not(t and D[rep(t)]==0) and all(D[d] in (-1,t) and not test(absolute,d,t) and not test(prior,d,t) for d in A)
            allowed.append(ok)
            if ok:counts[j][why]=counts[j].get(why,0)+1
        if any(allowed):
            any_counts[why]=any_counts.get(why,0)+1
            for d in A:
                q=d*N+t;out[q//8]|=1<<(q%8)
    require(bytes(out)==decompress(b64decode(cert['bitmask_zlib_base64'],validate=True)),'entire conditional delta')
    require(sha256(out).hexdigest()==cert['bitmask_sha256'] and sum(i.bit_count() for i in out)==2595,'size and digest')
    require(counts==cert['per_model_fresh_long_axis_hole_and_short_cap'] and any_counts==cert['new_in_any_previously_eligible_alternative'],'marginal counts')
    print(json.dumps({'models':[1857,1861],'conditional_short':1322,'five_literals_per_model':True,'fresh_conditional_cells':2595,'delta_sha256':sha256(out).hexdigest()}))

if __name__=='__main__':
    args=ArgumentParser(description=__doc__)
    args.add_argument('--shared-input',type=Path)
    args.add_argument('--work',type=Path)
    opt=args.parse_args()
    if opt.work:verify(opt.shared_input,opt.work)
    else:
        with TemporaryDirectory() as tmp:verify(opt.shared_input,Path(tmp))
