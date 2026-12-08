"""Checkpoint and verify a new range of the common diagonal-label graph."""
import argparse
import hashlib
import json
import math
import subprocess
import time
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

from catalog_external_seeds import normalize
from known_affine_grids import registry
from transpose_search import rational_square


def dump(path, document):
    tmp = path.with_suffix('.tmp')
    tmp.write_text(json.dumps(document,indent=2)+'\n')
    tmp.replace(path)


def five_witness(x,y,z):
    a,b=2*x*x,2*y*y
    rows,cols=[F(a),F(b),*z[:3]],[F(a),F(b),*z[3:]]
    assert len(set(rows))==len(set(cols))==5
    scale=math.lcm(*(v.denominator for v in [*rows,*cols]))**2
    aa=sorted(int(y*scale) for y in rows)
    bb=sorted(int(y*scale) for y in cols)
    low=aa[0]; aa=[v-low for v in aa]; bb=[v+low for v in bb]
    assert min(aa+bb)>=0
    roots=[[math.isqrt(u+v) for v in bb] for u in aa]
    assert all(r*r==u+v for u,rr in zip(aa,roots,strict=True) for r,v in zip(rr,bb,strict=True))
    return dict(rows=aa,columns=bb,roots=roots)


def run(opt):
    raw=opt.raw
    # Keep only completed seeds across interrupted runs.
    lines=raw.read_text().splitlines() if raw.exists() else []
    completed=[i for i,s in enumerate(lines) if s.startswith('seed ')]
    if any(s.startswith('witness ') for s in lines):return
    if completed:
        lines=lines[:completed[-1]+1]
        _,lx,ly,*_=lines[-1].split()
    else:
        lines=[];lx=ly='0'
    raw.write_text(''.join(line+'\n' for line in lines))
    t0=time.monotonic()
    with raw.open('a',buffering=1) as output:
        command=[str(opt.engine.resolve()),'--band',str(opt.lower),str(opt.upper),str(opt.q),lx,ly]
        with subprocess.Popen(command,stdout=subprocess.PIPE,text=True) as proc:
            for line in proc.stdout:
                output.write(line)
                if line.startswith('witness '):print(line,flush=True)
            if proc.wait():raise RuntimeError(f'engine exited {proc.returncode}')
    return round(time.monotonic()-t0,3)


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--lower',type=int,required=True)
    cli.add_argument('--upper',type=int,required=True)
    cli.add_argument('--q',type=int,required=True)
    cli.add_argument('--raw',type=Path,required=True)
    cli.add_argument('--engine',type=Path)
    cli.add_argument('--known',type=Path,nargs='+',required=True)
    cli.add_argument('--receipt',type=Path,required=True)
    cli.add_argument('--new-seeds',type=Path,required=True)
    cli.add_argument('--elapsed',type=float)
    opt=cli.parse_args()
    elapsed=run(opt) if opt.engine else opt.elapsed
    expected={(x,y) for y in range(opt.lower+1,opt.upper+1) for x in range(1,y)
              if (x*x+y*y)%2==0 and math.isqrt((x*x+y*y)//2)**2==(x*x+y*y)//2 and math.gcd(x,y)==1}
    reg=registry()
    for f in opt.known:
        for i,(marks,roots,origin) in enumerate(json.loads(f.read_text()),1):
            reg.add(tuple(sorted(roots)),[F(m)**2-roots[0]**2 for m in marks],dict(source=f.name,index=i),1)
    before=len(reg.grids)
    done=set(); stats=Counter(); rects=Counter(); new=[]; examples=[]; certificates=[]
    for line in opt.raw.read_text().splitlines():
        kind,xs,ys,*fields=line.split();x,y=int(xs),int(ys)
        assert (x,y) in expected
        if kind=='seed':
            assert (x,y) not in done
            done.add((x,y))
            n,passed,edges,count=map(int,fields)
            assert count==rects[x,y]
            stats.update(vertices=n,residue_survivors=passed,edges=edges,rectangles=count)
        elif kind=='rectangle':
            extra=list(map(F,fields));anchor=[F(2*x*x),F(2*y*y)]
            fixed,offsets=anchor+extra[:3],anchor+extra[3:]
            assert len(set(fixed))==5 and len(set(offsets))==4
            assert all(rational_square(a+b) for a in fixed for b in offsets)
            assert all(math.isqrt((v+anchor[0]).denominator)<=opt.q for v in extra)
            row=normalize(fixed,offsets,dict(source='Extended diagonal graph search',diagonal_seed=[x,y],
                                             root_band=[opt.lower,opt.upper],root_denominator_bound=opt.q))
            marks,roots,data=row
            target=reg.add(tuple(roots),[F(m)**2-roots[0]**2 for m in marks],{},2)
            if target>=before and target==before+len(new):new.append(row)
            rects[x,y]+=1
            examples.append(dict(diagonal_seed=[x,y],five=sorted(map(str,fixed)),four=sorted(map(str,offsets)),
                                 target_class=target))
        elif kind=='witness':
            cert=five_witness(x,y,list(map(F,fields)));certificates.append(cert);print('FIVE',json.dumps(cert),flush=True)
        else:raise ValueError(kind)
    assert done==expected or certificates
    dump(opt.new_seeds,new)
    dump(opt.receipt,dict(lower_exclusive=opt.lower,upper_inclusive=opt.upper,denominator_bound=opt.q,
                          tested_seeds=len(done),total_seeds=len(expected),elapsed_seconds=elapsed,
                          totals=dict(stats),prior_classes=before,additional_classes=len(new),
                          raw_sha256=hashlib.sha256(opt.raw.read_bytes()).hexdigest(),
                          new_seeds_sha256=hashlib.sha256(opt.new_seeds.read_bytes()).hexdigest(),
                          rectangles=examples,witnesses=certificates))
    print(len(done),'seed pairs;',dict(stats),';',len(new),'new shapes;',len(certificates),'witnesses.',flush=True)
if __name__=='__main__':main()
