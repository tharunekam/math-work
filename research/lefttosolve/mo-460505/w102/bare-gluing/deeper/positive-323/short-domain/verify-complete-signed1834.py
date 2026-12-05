"""Recheck the second and later D(1297)=1834 feedback by the original C++ projector."""
from argparse import ArgumentParser
from base64 import b64decode
from hashlib import sha256
from pathlib import Path
import json
import struct
import subprocess
from tempfile import TemporaryDirectory
from zlib import decompress

HERE=Path(__file__).resolve().parent
N=2187
def need(x,msg):
    if not x:raise ValueError(msg)
def read(p):return json.loads(p.read_bytes())
def unpack(obj):return decompress(b64decode(obj['bitmask_zlib_base64'],validate=True))
def add(x,y):
    s=0
    for k in (1,3,9,27,81,243,729):
        s+=k*((x//k%3+y//k%3)%3)
    return s

def check(base,out,stage):
    out.mkdir(parents=True,exist_ok=True)
    if base is None:
        base=out/'inputs'
        subprocess.run(['node',HERE/'reconstruct-1996-incidence-input.mjs',base],check=True)
    source=(HERE/'project-1996-conditional-pencils.cpp').read_text()
    require_count='if(count!=43)throw runtime_error("uncovered line types");'
    need(source.count(require_count)==1,'pencil count patch')
    marker=out/'project-feedback.cpp'
    marker.write_text(source.replace(require_count,require_count.replace('43','std::stoi(argv[7])')).replace('argc!=6&&argc!=7','argc!=8').replace('if(argc==7)','if(argc==8)').replace('prefix=argc==7?','prefix=argc==8?'))
    binary=out/'project-feedback'
    subprocess.run(['g++','-O2','-std=c++17',marker,'-o',binary],check=True)
    absolute=unpack(read(HERE/'absolute-signed-623903.json'))
    need(sha256(absolute).hexdigest()=='bdad80868953bcfc7ec45620d69a464c255069aeb0022831e524915c716c2101','absolute input')
    mask_path=out/'absolute.bin';mask_path.write_bytes(absolute)
    prior=read(HERE/'vector-1297-1834-shared-pencil-mask.json')
    direct=unpack(read(HERE/'signed1834-forces-short1322.json'))
    evidence=read(HERE/'signed1834-second-pencil-feedback.json')
    models=[m for m in read(HERE/'vector-1297-rare-models.json') if m['t']==1834]
    need(sorted(m['template'] for m in models)==[1857,1861],'alternatives')
    previous=[];next_masks=[];third_masks=[];assigned_by_model=[]
    for m in models:
        sig=m['template'];ev=dict(evidence['models'])[sig]
        tsv=out/'model.tsv';tsv.write_text(''.join(f'{a} {b}\n' for a,b in m['table']))
        raw=bytearray((base/'geometry.bin').read_bytes())
        def project(path,mask,count):
            r=subprocess.run([binary,path,base/'labels.bin',base/'flags.bin',mask,out,tsv,str(count)],check=True,capture_output=True,text=True)
            return json.loads(r.stdout),(out/'model-conditional-projected-flags.bin').read_bytes(),(out/'model-conditional-forbidden-sums.bin').read_bytes()
        _,_,old=project(base/'geometry.bin',base/'raw-mask-baseline.bin',43)
        require_prior=next(q for q in prior['models'] if q['model']==sig)
        need(sha256(old).hexdigest()==require_prior['model_mask_sha256'],'old mask')
        previous.append(old)
        D=list(struct.unpack('<2187h',raw[:2*N]))
        for axis,t in m['table']:D[axis]=D[add(axis,axis)]=t
        D[1322]=D[1876]=0
        assigned_by_model.append(D)
        for x in (1322,1876):struct.pack_into('<h',raw,2*x,0)
        geo=out/'geometry-added.bin';geo.write_bytes(raw)
        stats,flags,mask=project(geo,mask_path,44);next_masks.append(mask)
        need(sha256(flags).hexdigest()==ev['flags'] and sha256(mask).hexdigest()==ev['mask'],'independent second-stage projection mask and flags')
        need(stats['line_pencils']==44 and stats['conditional_equivalences']==ev['merges'],'second-stage geometric counts')
        pos=[0,271,1308,137];mapped=[add(p,1781) for p in pos]
        need(mapped==[1781,1968,137,1834] and [flags[N*2722+p] for p in pos]==[1]*4 and [flags[N*2400+p] for p in mapped]==[1,1,1,2],'two different translated planes')
        need(add(0,add(271,1308))==850,'forced total')
        ds={min(add(p,add(q,q)),add(q,add(p,p))) for p in pos[:3] for q in pos[:3] if p!=q}
        need(ds=={271,1121,1308},'forced axes')
        if stage>=45:
            third=read(HERE/'signed1834-third-pencil-feedback.json')
            ev3=dict(third['models'])[sig]
            for x in ds:
                for u in (x,add(x,x)):struct.pack_into('<h',raw,2*u,850)
            geo.write_bytes(raw)
            s3,f3,m3=project(geo,mask_path,45)
            third_masks.append(m3)
            need(sha256(f3).hexdigest()==ev3['flags'] and sha256(m3).hexdigest()==ev3['mask'] and s3['line_pencils']==45 and s3['conditional_equivalences']==ev3['merges'],'third-stage projection')
        print(json.dumps({'model':sig,'stage':stage,'second_flags':ev['flags'],'second_mask':ev['mask'],'forced_signed_line':850}),flush=True)
    delta=bytes(((x|a)&(y|b))&(~((a&b)|d|u)&255) for a,b,x,y,d,u in zip(*previous,*next_masks,direct,absolute))
    cmp=evidence['incremental_after_prior_2595_cells']
    need(delta==unpack(cmp) and sha256(delta).hexdigest()==cmp['bitmask_sha256'],'exact common fresh signed cells')
    need(sum(x.bit_count() for x in delta)==10899,'second-stage count')
    print('10899 conditional cells and forced sum 850 on [271,1121,1308] verified',flush=True)
    if stage<45:return
    def rep(d):return min(d,add(d,d))
    def bit(mask,d,t):
        q=d*N+t
        return mask[q//8]>>(q%8)&1
    new_850=set()
    for d in (271,1121,1308):
        for t in range(N):
            if t==850 or t and rep(t)==d:continue
            A=tuple(sorted({d,rep(add(d,t)),rep(add(d,add(t,t)))}))
            new_850.add((A,t))
    new_850.add(((rep(850),),0))
    excluded=bytearray(len(absolute))
    for A,t in new_850:
        possible=False
        for j,D in enumerate(assigned_by_model):
            if t and D[rep(t)]==0:continue
            if all(D[a] in (-1,t) and all(not bit(m,a,t) for m in [absolute,direct,previous[j],next_masks[j]]) for a in A):
                possible=True;break
        if possible:
            for a in A:
                q=a*N+t;excluded[q//8]|=1<<(q%8)
    direct_fact=third['direct_850_complement_above_44']
    need(bytes(excluded)==unpack(direct_fact) and sum(x.bit_count() for x in excluded)==8345,'direct implications at all three axes and hole')
    result=bytearray(len(excluded))
    for i,(a,b,c,d,e,f,u,v,w) in enumerate(zip(*previous,*next_masks,*third_masks,absolute,direct,excluded)):
        p,q=a|c,b|d
        result[i]=(p|e)&(q|f)&(~((p&q)|u|v|w)&255)
    indirect=third['pencil_45_fresh_beyond_direct']
    need(bytes(result)==unpack(indirect) and sha256(result).hexdigest()==indirect['bitmask_sha256'],'entire new 45-pencil signed cube')
    need(sum(x.bit_count() for x in result)==70983,'forty-five-pencil delta cardinality')
    print(json.dumps({'extra_direct_850':8345,'new_45_pencil_cells':70983,'increment_over_prior':2595+10899+8345+70983,'final_sha256':sha256(result).hexdigest()}),flush=True)

if __name__=='__main__':
    p=ArgumentParser(description=__doc__);p.add_argument('--shared-input',type=Path);p.add_argument('--work',type=Path);p.add_argument('--stage',choices=[44,45],type=int,default=45);a=p.parse_args()
    if a.work:check(a.shared_input,a.work,a.stage)
    else:
        with TemporaryDirectory() as d:check(a.shared_input,Path(d),a.stage)
