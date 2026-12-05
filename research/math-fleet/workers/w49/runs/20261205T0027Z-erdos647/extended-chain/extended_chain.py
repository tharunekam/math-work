"""Exact 15-shift screen for the disjoint 15 mod 17 family."""
import argparse
from collections import Counter
import gzip
import hashlib
import json
import math
from pathlib import Path
from certificates import PrimeCertificates, check_primes, evaluate, factorization, small_primes

K=20952672380640
R=6
D=(1,2,3,4,5,6,8,9,10,12,15,16,18,20,24)
FIXED=(1,2,3,4,6,8,12,16,24)
START=100000000
COUNT=2**29
BOUND=4000

def endpoint(v):
    return K*(17*v+R)

def cofactor(n,d):
    if d in FIXED:
        return n//d-1
    if d==15:
        assert (n-d)%255==0
        q=(n-d)//255
        return q if math.gcd(q,255)==1 else None
    p=5 if d in (5,10,20) else 3
    j=(d&-d).bit_length()-1
    q=(n-d)//(2**j)
    a=0
    while q%p==0:
        a+=1
        q//=p
    assert a>=(1 if p==5 else 2)
    return q if a<=(2 if p==5 else 4) else None

def composite(q,base):
    if q<2:return True
    if q%2==0:return q!=2
    d=q-1
    while d%2==0:d//=2
    x=pow(base,d,q)
    if x==1:return False
    while d<q-1:
        if x==q-1:return False
        x=x*x%q
        d*=2
    return True

def mask_search(start,count):
    block=2**20
    masks=[]
    for p in small_primes(BOUND):
        if K*17%p==0:continue
        rs={(d*pow(K,-1,p)-R)*pow(17,-1,p)%p for d in D}
        word=sum(1<<r for r in rs)
        span=p
        while span<block+p:
            word|=word<<span
            span*=2
        masks.append((p,word))
    result=[]
    for lo in range(start,start+count,block):
        size=min(block,start+count-lo)
        rejected=0
        for p,word in masks:rejected|=word>>(lo%p)
        allowed=(((1<<size)-1)&~rejected).to_bytes((size+7)//8,'little')
        for j,byte in enumerate(allowed):
            while byte:
                bit=byte&-byte
                result.append(lo+8*j+bit.bit_length()-1)
                byte^=bit
    return result

def independent_sieve(start,count):
    import numpy as np
    block=2**19
    rules=[]
    for p in range(BOUND,1,-1):
        if any(p%q==0 for q in range(2,math.isqrt(p)+1)) or K*17%p==0:continue
        rs={(d-K*R)*pow(17*K,-1,p)%p for d in reversed(D)}
        assert all(endpoint(r)%p in {d%p for d in D} for r in rs)
        rules.append((p,rs))
    result=[]
    for lo in range(start,start+count,block):
        size=min(block,start+count-lo)
        hits=np.zeros(size,dtype=np.bool_)
        for p,rs in rules:
            for r in rs:hits[(r-lo)%p::p]=True
        result.extend((lo+np.flatnonzero(~hits)).tolist())
    return result

def run(start,count,out):
    assert start>=1 and count>0 and endpoint(start)>2*K
    assert (endpoint(start)-max(D))//255>BOUND
    assert K%360360==0 and K*R%17==15
    assert all(p>37 for p in small_primes(BOUND) if K*17%p)
    vs=mask_search(start,count)
    cert=PrimeCertificates(); rows=[]; rejects=[]; strong=[]
    for v in vs:
        n=endpoint(v)
        for d in D:
            q=cofactor(n,d)
            if q is None:
                rejects.append([v,d,'valuation']);break
            if composite(q,2):
                rejects.append([v,d,'base2',str(q)]);break
        else:
            strong.append(v)
            for d in D:
                q=cofactor(n,d);f=factorization(q)
                if f!={q:1}:
                    rejects.append([v,d,'factor',str(q),f]);break
                cert.certify(q)
            else:
                row=evaluate(n,cert);row['v']=v;rows.append(row)
    assert len(vs)==len(rows)+len(rejects)
    packet={'domain':{'coefficient':K,'modulus':17,'residue':R,'first':start,'count':count,'last':start+count-1,'shifts':D,'sieve_bound':BOUND},'survivors':vs,'rejects':rejects,'rows':rows,'prime_certificates':cert.entries}
    raw=json.dumps(packet,sort_keys=True,separators=(',',':')).encode()
    out.mkdir(parents=True,exist_ok=True)
    (out/'evidence.json.gz').write_bytes(gzip.compress(raw,mtime=0))
    hist=Counter(r['first_failure'] for r in rows)
    result={'domain':packet['domain'],'sieve_survivors':len(vs),'strong_tuple_survivors':len(strong),'certified_tuples':len(rows),'prime_certificates':len(cert.entries),'failure_histogram':dict(hist),'full_witnesses':hist[None],'best':max(rows,key=lambda r:(r['first_failure'] is None,r['first_failure'] or 0,-r['n']),default=None),'evidence_sha256':hashlib.sha256(raw).hexdigest()}
    (out/'result.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2),flush=True)

def replay(start,count,out):
    raw=gzip.decompress((out/'evidence.json.gz').read_bytes());packet=json.loads(raw);result=json.loads((out/'result.json').read_bytes())
    assert hashlib.sha256(raw).hexdigest()==result['evidence_sha256']
    assert packet['domain']==result['domain']=={'coefficient':K,'modulus':17,'residue':R,'first':start,'count':count,'last':start+count-1,'shifts':list(D),'sieve_bound':BOUND}
    assert start>=1 and count>0 and (endpoint(start)-max(D))//255>BOUND
    assert K%360360==0 and K*R%17==15
    vs=independent_sieve(start,count)
    assert vs==packet['survivors']
    ps=check_primes(packet['prime_certificates']);seen=set()
    for v,d,typ,*extra in packet['rejects']:
        assert v not in seen and d in D;seen.add(v)
        q=cofactor(endpoint(v),d)
        if typ=='valuation':assert q is None
        elif typ=='base2':
            assert q is not None and q>2 and q%2==1 and str(q)==extra[0]
            e=q-1;t=(e&-e).bit_length()-1;odd=e>>t
            assert pow(2,odd,q)!=1 and all(pow(2,odd<<j,q)!=q-1 for j in range(t))
        else:
            assert typ=='factor' and str(q)==extra[0]
            f={int(p):e for p,e in extra[1].items()}
            assert math.prod(p**e for p,e in f.items())==q and sum(f.values())>=2 and all(p>=2 and e>=1 for p,e in f.items())
    hist=Counter()
    for row in packet['rows']:
        v=row['v'];n=row['n'];fail=row['first_failure'];tests=row['tests']
        assert v not in seen and n==endpoint(v);seen.add(v)
        assert all(cofactor(n,d) in ps for d in D)
        if fail is None:assert (len(tests)+3)**6>=139**6*n
        else:assert type(fail) is int and 1<=fail<n and len(tests)==fail
        for k,t in enumerate(tests,1):
            f={int(p):e for p,e in t['factors'].items()}
            assert t['k']==k and set(f)<=ps and all(e>=1 for e in f.values())
            assert math.prod(p**e for p,e in f.items())==n-k
            assert math.prod(e+1 for e in f.values())==t['tau'] and (t['tau']>k+2)==(k==fail)
        hist[fail]+=1
    assert seen==set(vs) and len(vs)==result['sieve_survivors']
    assert len(packet['rows'])==result['certified_tuples'] and len(ps)==result['prime_certificates']
    assert {('null' if k is None else str(k)):v for k,v in hist.items()}==result['failure_histogram']
    assert hist[None]==result['full_witnesses']
    assert max(packet['rows'],key=lambda r:(r['first_failure'] is None,r['first_failure'] or 0,-r['n']),default=None)==result['best']
    audit={'domain':packet['domain'],'evidence_sha256':result['evidence_sha256'],'sieve_survivors':len(vs),'certified_tuples':len(packet['rows']),'certified_primes':len(ps),'first_failure_histogram':dict(hist),'full_witnesses':hist[None]}
    (out/'replay.json').write_text(json.dumps(audit,indent=2)+'\n');print('independent replay',audit,flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--start',type=int,default=START)
    parser.add_argument('--count',type=int,default=COUNT)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--replay',action='store_true')
    args=parser.parse_args()
    if args.replay:replay(args.start,args.count,args.output)
    else:run(args.start,args.count,args.output)
