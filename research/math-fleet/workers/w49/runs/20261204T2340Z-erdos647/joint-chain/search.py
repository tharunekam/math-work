"""Search synchronized prime chains in one index shard of Erdős 647."""
import argparse
import gzip
import hashlib
import json
import math
import resource
import time
from collections import Counter
from pathlib import Path

from certificates import PrimeCertificates, check_primes, evaluate, factorization, small_primes

HERE=Path(__file__).resolve().parent
K=360360*4*19*23*29*31*37
R=13*pow(K,-1,17)%17
D=(1,2,3,4,6,8,12)
START=100000111
COUNT=2**29
CAP=4000
BLOCK=2**21

def endpoint(v):
    return K*(17*v+R)

def strong(x,a):
    d=x-1
    e=(d&-d).bit_length()-1
    z=pow(a,d>>e,x)
    if z in (1,x-1):return True
    for _ in range(1,e):
        z=z*z%x
        if z==x-1:return True
    return False

def rules():
    out=[]
    for p in small_primes(CAP):
        rs=set()
        for d in D:
            coeff=17*(K//d)
            offset=(K//d)*R-1
            if coeff%p:
                rs.add(-offset*pow(coeff,-1,p)%p)
            else:
                assert offset%p
        if rs:out.append((p,sorted(rs)))
    return out

def run(start,count,directory):
    assert start>=0 and count>0 and endpoint(start)//max(D)-1>CAP
    t=time.monotonic()
    directory.mkdir(parents=True,exist_ok=True)
    ps=rules();cert=PrimeCertificates();rows=[];screened=mrpass=0;exceptions=[]
    for pos in range(start,start+count,BLOCK):
        size=min(BLOCK,start+count-pos)
        flags=bytearray(b'\1')*size
        for p,rs in ps:
            phase=pos%p
            for r in rs:
                off=(r-phase)%p
                if off<size:
                    flags[off::p]=bytes((size-1-off)//p+1)
        screened+=flags.count(1)
        i=flags.find(1)
        while i>=0:
            v=pos+i;n=endpoint(v)
            forms=[n//d-1 for d in D]
            if all(strong(q,2) for q in forms):
                mrpass+=1
                composite=None
                for q in forms:
                    powers=factorization(q)
                    if powers!={q:1}:
                        composite={'v':v,'q':q,'factorization':powers}
                        break
                if composite:
                    exceptions.append(composite)
                else:
                    for q in forms:cert.certify(q)
                    row=evaluate(n,cert)
                    row['v']=v
                    row['dyadic_extension_16']=None
                    row['dyadic_extension_32']=None
                    # Optional extra dyadic prime cofactors are certified if present.
                    for d in (16,32):
                        q=n//d-1
                        assert n%d==0 and q>=2
                        if not strong(q,2):
                            row['dyadic_extension_'+str(d)]=False
                        elif factorization(q)=={q:1}:
                            cert.certify(q)
                            row['dyadic_extension_'+str(d)]=True
                        else:
                            row['dyadic_extension_'+str(d)]=False
                    rows.append(row)
                    if row['first_failure'] is None:
                        (directory/'full-witness.json').write_text(json.dumps({'row':row,'prime_certificates':cert.entries}))
                        print('FULL WITNESS',n,flush=True)
            i=flags.find(1,i+1)
        if ((pos-start)//BLOCK+1)%32==0:
            print(pos+size-start,'indices,',len(rows),'prime tuples,',round(time.monotonic()-t,1),'s',flush=True)
    primes=check_primes(json.loads(json.dumps(cert.entries)))
    domain=dict(coefficient=K,residue=R,modulus=17,required_divisors=D,start_index=start,count=count,
                final_index=start+count-1,n_min=endpoint(start),n_max=endpoint(start+count-1),sieve_prime_bound=CAP)
    packet={'domain':domain,'small_prime_survivors':screened,'base2_survivors':mrpass,
            'base2_pseudoprime_tuple_rejections':exceptions,'prime_certificates':cert.entries,'rows':rows}
    raw=(json.dumps(packet,separators=(',',':'))+'\n').encode()
    (directory/'evidence.json.gz').write_bytes(gzip.compress(raw,mtime=0))
    hist=Counter(r['first_failure'] for r in rows)
    best=max(rows,key=lambda r:(r['first_failure'] or 10**20,-r['n'])) if rows else None
    result={'domain':domain,'small_prime_survivors':screened,'base2_survivors':mrpass,'certified_joint_tuples':len(rows),
            'primes_certified':len(primes),'histogram':dict(sorted(hist.items(),key=lambda z:z[0] or 10**20)),
            'optional_dyadic_16':sum(r['dyadic_extension_16'] for r in rows),'optional_dyadic_16_and_32':sum(
                r['dyadic_extension_16'] and r['dyadic_extension_32'] for r in rows),
            'best':best,'full_witnesses':hist[None],'evidence_sha256':hashlib.sha256(raw).hexdigest()}
    (directory/'result.json').write_text(json.dumps(result,indent=2)+'\n')
    elapsed=time.monotonic()-t
    perf=dict(seconds=elapsed,parameters_per_second=count/elapsed,peak_rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    (directory/'search-performance.json').write_text(json.dumps(perf,indent=2)+'\n')
    print('finished',len(rows),'prime tuples',hist,perf,flush=True)

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--start-index',type=int,default=START)
    cli.add_argument('--count',type=int,default=COUNT)
    cli.add_argument('--output-dir',type=Path,default=HERE)
    args=cli.parse_args()
    run(args.start_index,args.count,args.output_dir)
