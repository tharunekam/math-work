"""Independently replay certificates parsed directly from the assembled Lean source.

Read only the submitted numeral tables and their indexing definitions. Rebuild both
partition sequences from Euler's pentagonal product, then verify each signed scalar
or quadratic order certificate using independent integer operations.
"""
import argparse
from hashlib import sha256
import json
from math import gcd, prod
from pathlib import Path
import re


def extract_codes(text, kind, n):
    groups = re.findall(r'private def '+kind+r'Block(\d+) : Array Nat := #\[([^\]]*)\]', text)
    width = int(re.search(r'\('+kind+r'Block \(i / (\d+)\)\)\[i % \1\]', text).group(1))
    assert len(groups) == (n+width-1)//width
    result = []
    for b,(label,fields) in enumerate(groups):
        assert int(label)==b and re.search(r'\| '+label+r' => '+kind+r'Block'+label+r'\b',text)
        block = [int(x,0) for x in fields.split(',')]
        assert len(block)==min(width,n-b*width)
        result.extend(block)
    return result


def take(z):
    answer = 0
    for shift in range(0,48*7,7):
        z,byte = divmod(z,256)
        answer |= (byte&127)<<shift
        if byte<128:
            return answer,z
    raise ValueError('Varint exceeds the source fuel')


def factors(z,known):
    fs = []
    while z:
        f,z = take(z)
        assert f>0
        index,more = divmod(f-1,2)
        assert index<len(known)
        exponent = 1
        if more:
            exponent,z = take(z)
        assert exponent>0
        fs.append((known[index],exponent))
    assert 0<len(fs)<=32
    assert [q for q,e in fs]==sorted(set(q for q,e in fs))
    return fs


def counts():
    nmax=1000
    terms=[]
    for k in range(1,nmax):
        g=k*(3*k-1)//2
        if g>nmax:
            break
        for t in (g,g+k):
            terms.append((t,(-1)**k))
    p=[1]
    for n in range(1,nmax+1):
        p.append(-sum(sign*p[n-t] for t,sign in terms if t<=n))
    q=[p[n]+sum(sign*p[n-2*t] for t,sign in terms if 2*t<=n) for n in range(nmax+1)]
    return p,q


def square_root_pair_power(v,d,e,n):
    x,y=1,0
    for bit in bin(e)[2:]:
        x,y=(x*x+d*y*y)%n,(2*x*y)%n
        if bit=='1':
            x,y=(x*v[0]+d*y*v[1])%n,(x*v[1]+y*v[0])%n
    return x,y


def audit(path):
    data=path.read_bytes()
    s=data.decode()
    total=int(re.search(r'def ordinaryCount : Nat := (\d+)',s).group(1))
    ordinary=extract_codes(s,'ordinary',total)
    witnesses=extract_codes(s,'witness',1001)
    assert witnesses[:2]==[0,0]
    p,q=counts()
    for key,values in (('pValue',p),('qValue',q)):
        m=re.search(r'def '+key+r' .*? := digit (\d+) (0x[0-9a-fA-F]+)',s)
        width,packed=int(m.group(1)),int(m.group(2),16)
        assert all((packed>>(width*i))%2**width==v for i,v in enumerate(values))
    known=[]
    for i,code in enumerate(ordinary):
        n,tail=take(code)
        base,tail=take(tail)
        if i==0:
            assert (n,base,tail)==(2,0,0)
        else:
            fs=factors(tail,known)
            assert prod(r**e for r,e in fs)==n-1
            assert pow(base,n-1,n)==1
            assert all(pow(base,(n-1)//r,n)!=1 for r,e in fs)
        known.append(n)
    tags=[0,0]
    peak=0
    for i in range(2,1001):
        k,z=take(witnesses[i])
        index,z=take(z)
        assert 1<=k<=i
        n=k*p[i]*q[i]*(p[i]-q[i])-1
        assert n>1
        peak=max(peak,n.bit_length())
        if index:
            assert not z and known[index-1]==n
            tags[0]+=1
            continue
        D,z=take(z)
        v,z=take(z)
        fs=factors(z,known)
        assert prod(r**e for r,e in fs)==n+1
        inv=pow((v*v-D)%n,n-2,n)
        g=(v*v+D)*inv%n,2*v*inv%n
        assert square_root_pair_power(g,D,n+1,n)==(1,0)
        for r,_ in fs:
            a,b=square_root_pair_power(g,D,(n+1)//r,n)
            assert gcd(n,gcd(a-1,b))==1
        tags[1]+=1
    return {'source_bytes':len(data),'source_sha256':sha256(data).hexdigest(),
            'independent_partition_indices':1001,'ordinary_certificate_rows':total,
            'scalar_witnesses':tags[0],'quadratic_witnesses':tags[1],
            'maximum_bit_length':peak,'complete_interval':[2,1000]}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source',type=Path)
    parser.add_argument('--receipt',type=Path)
    args=parser.parse_args()
    report=json.dumps(audit(args.source),indent=2)+'\n'
    if args.receipt:
        args.receipt.write_text(report)
    print(report,end='')
