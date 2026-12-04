"""Screen a third-column quadratic cover by the low-genus (1,4) row pair.

Read the companion notes for the rank-jump necessity and the projective
coefficient convention. Output represents every constant squareclass.
"""
import argparse
from pathlib import Path
import os
import subprocess
import tempfile
import numpy as np
from branch_sieve import HERE, RUNTIME, COMPUTE, read_data


def initial_forms(height):
    interval=np.arange(-height,height+1,dtype=np.int32)
    b,c=np.meshgrid(interval,interval,indexing="ij")
    pieces=[]
    for a in range(height+1):
        ok=(b*b!=4*a*c)&(np.gcd(np.gcd(a,b),c)==1)
        if a==0:ok &= b>0
        pieces.append(np.stack((np.full_like(b[ok],a),b[ok],c[ok]),axis=1))
    return np.concatenate(pieces)


def orbit_map(p):
    inv=np.array([0]+[pow(i,-1,p) for i in range(1,p)],dtype=np.int32)
    w=next(i for i in range(2,p) if pow(i,3,p)==1)
    # The key is the usual projective affine chart followed by the infinity line.
    affine=np.arange(p*p,dtype=np.int32)
    lpart=np.arange(p,dtype=np.int32)
    forms=np.concatenate((np.stack((np.ones_like(affine),affine//p,affine%p),1),
                          np.stack((np.zeros_like(lpart),np.ones_like(lpart),lpart),1),
                          np.array([[0,0,1]],dtype=np.int32)))
    def key(a,b,c):
        a,b,c=a%p,b%p,c%p
        return np.where(a,((b*inv[a])%p)*p+(c*inv[a])%p,
                        np.where(b,p*p+(c*inv[b])%p,p*p+p))
    keys=[]
    a,b,c=forms.T
    for x,z in ((a,c),(c,a)):
        for d in (1,w,w*w%p):
            keys.append(key(x*(d*d%p),b*d,z))
    return forms,np.minimum.reduce(keys),key


def get_rows(p,forms):
    out=HERE/"rowpair_residues"
    out.mkdir(exist_ok=True)
    path=out/f"p{p}.tsv"
    known=read_data(path)
    todo=sorted(set(forms)-set(known))
    if not todo:return known
    base=(HERE/"rowpair_rank.gp").read_text().split('print("squarefree model degree')[0]
    compute=COMPUTE.replace("!=1350","!=42").replace("t^1350","t^42").replace("450*k","14*k").replace("0,16","0,-432")
    source=base+f"p={p};models={list(map(list,todo))};\n"+compute
    env=os.environ.copy()
    env["LD_LIBRARY_PATH"]=str(RUNTIME/"usr/lib/x86_64-linux-gnu")
    with tempfile.NamedTemporaryFile("w",suffix=".gp") as tmp,path.open("a",buffering=1) as output:
        tmp.write(source);tmp.flush()
        result=subprocess.Popen([RUNTIME/"usr/bin/gp","-fq",tmp.name],env=env,
                                stdout=subprocess.PIPE,text=True)
        for line in result.stdout:
            if not line.startswith("DATA "):continue
            vec,vals=line[5:].split("]")
            row=tuple(int(x) for x in vec.strip(" [").split(","))
            ns=tuple(map(int,vals.split()))
            known[row]=ns
            print(*row,*ns,file=output)
        assert result.wait()==0
    assert all(q in known for q in forms)
    return known


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("height",type=int)
    ap.add_argument("primes",nargs="+",type=int)
    args=ap.parse_args()
    candidates=initial_forms(args.height)
    print("initial primitive branch forms",args.height,len(candidates),flush=True)
    for p in args.primes:
        forms,orbits,key=orbit_map(p)
        ids=orbits[key(*candidates.T)]
        used=np.unique(ids)
        tab=get_rows(p,[tuple(map(int,v)) for v in forms[used]])
        typ=np.zeros(len(forms),dtype=np.int8)
        for i in used:
            v=tab[tuple(forms[i])]
            typ[i]=2 if v[0]<0 else int(any(v))
        result=typ[ids]
        print("p",p,"orbits",len(used),"excluded",np.count_nonzero(result==0),
              "pass",np.count_nonzero(result==1),"collision",np.count_nonzero(result==2),flush=True)
        candidates=candidates[result>0]
        if not len(candidates):break
    np.savetxt(HERE/f"rowpair_candidates_H{args.height}.tsv",candidates,fmt="%d")
    print("remaining",len(candidates),flush=True)


if __name__=="__main__":main()
