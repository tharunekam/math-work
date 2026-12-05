"""Screen a half-open interval of signed vector-host assignments for a specified bare sum."""
import argparse
from collections import Counter
import base64
import ctypes
from hashlib import sha256
import json
from pathlib import Path
import runpy
import sys
import zlib


def need(ok,msg):
    if not ok:
        raise ValueError(msg)


def digits(x):
    return [x//3**j%3 for j in range(6,-1,-1)]


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for k in ('canonical','geometry','checker','domain','output-dir'):
        p.add_argument('--'+k,type=Path,required=True)
    p.add_argument('--fragment-census',type=Path)
    p.add_argument('--exclude-mask',type=Path,action='append',default=[])
    p.add_argument('--first',type=int,required=True)
    p.add_argument('--stop',type=int,required=True)
    args=p.parse_args()
    sys.path.insert(0,str(args.geometry.resolve()))
    from verify_wide import source_table, neg, sub, rep, line
    from advance import direct_table,cut_certificate
    content=args.domain.read_bytes()
    raw=json.loads(content)['disjoint']
    t=raw['row']['sum'];d=1446
    domain=raw['signs'];length=len(domain)
    need(t==410 and length==1120 and len(set(tuple(r) for r in domain))==length,'Predecessor signed domain has changed')
    need(0<=args.first<args.stop<=length and args.first%8==0 and args.stop%8==0,'Use whole half-open blocks of eight')
    binary=sha256(args.checker.read_bytes()).hexdigest()
    need(binary=='9fbfb6803f5eccec9aedb331b36b5b53115e0ca432a5ed960a492ec2bf4a3862','Unexpected checker')
    lib=ctypes.CDLL(str(args.checker.resolve()))
    check=runpy.run_path(str(args.canonical/'screen-one-bose-orbit.py'))['check']
    T=ctypes.c_short*2187
    good=None
    if args.fragment_census:
        good={tuple(v) for v in json.loads(args.fragment_census.read_bytes())['candidates']['sum_410']['positive']}
        need(len(good)==1068,'Unexpected compulsory fragment census')
    masks={}
    for path in args.exclude_mask:
        meta=json.loads(path.read_bytes());buf=zlib.decompress(base64.b64decode(meta['bitmask_zlib_base64']));digest=sha256(buf).hexdigest()
        need(digest==meta['bitmask_sha256'],'Mask commit differs');masks[digest]=buf
    base=source_table(args.canonical,323)
    for u in line(d,t)-{rep(t)}:
        for v in (u,neg(u)):
            need(base.setdefault(v,t)==t,'Inconsistent sum')
    seed=list(map(digits,(0,d,sub(t,d))))
    args.output_dir.mkdir(parents=True,exist_ok=True)
    inp=sha256(content).hexdigest()
    for start in range(args.first,args.stop,8):
        path=args.output_dir/f'signs-{start:04}-{start+8:04}.json'
        if path.exists():
            saved=json.loads(path.read_bytes())
            need(saved['source_sha256']==inp and saved['interval']==[start,start+8] and len(saved['results'])==8,'Old receipt mismatch')
            continue
        results=[]
        for idx,(v,a,sa,sv) in enumerate(domain[start:start+8],start):
            host={'vertex_v':digits(v),'vertex_a':digits(a),'signs':[sa,sv]}
            D=direct_table(base,seed,host)
            need(len(D) in (242,244), 'Disjoint host may overlap the bare system only along its vertical short direction')
            clashes=[[u,value,h] for u,value in D.items() if u==rep(u) for h,m in masks.items() if m[(u*2187+value)//8]&(1<<((u*2187+value)%8))]
            if good is not None and (v,a,sa,sv) not in good:
                proof=('forbidden vector-host intersection',None,[])
            elif clashes:
                proof=('physically prohibited signed sum',None,sorted(clashes))
            else:
                proof=check(lib,T(*(D.get(k,-1)for k in range(2187))))
            stage,code,w=proof
            row={'index':idx,'orientation':[v,a,sa,sv],'status':stage,'code':code,'checker_detail':w}
            if stage=='mandatory triangle':
                row['certificate']=cut_certificate(D,[0,w[0],w[1]],code)
                need(row['certificate']['size']==w[2],'Nominal witness did not reconstruct')
            results.append(row)
        receipt={'sample':323,'direction':1446,'sum':t,'source_sha256':inp,'binary_sha256':binary,'interval':[start,start+8],
                 'total_domain':length,'applied_forbidden_sum_masks':sorted(masks),'fragment_domain_sha256':sha256(args.fragment_census.read_bytes()).hexdigest()if args.fragment_census else None,'results':results,'outcomes':dict(Counter(r['status']for r in results)),'ambient_completion_proved':False}
        path.with_suffix('.tmp').write_text(json.dumps(receipt,sort_keys=True,separators=(',',':'))+'\n')
        path.with_suffix('.tmp').replace(path)
        print(path.name,receipt['outcomes'],flush=True)

if __name__=='__main__':
    main()
