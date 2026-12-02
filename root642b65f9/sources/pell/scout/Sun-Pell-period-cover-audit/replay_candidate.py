"""Independent verifier of the certificate format produced by verify_candidate.py."""
from argparse import ArgumentParser
from json import loads
from math import gcd
from pathlib import Path


def compose(a,b):
    v,w,x,y=a; j,k,l,m=b
    return v*j+w*l,v*k+w*m,x*j+y*l,x*k+y*m


def pell(i):
    result=(1,0,0,1);p=(0,1,1,2)
    while i:
        if i%2:result=compose(result,p)
        p=compose(p,p);i//=2
    return result[1]


def verify(record):
    n=int(record['n']); k=record['multiplier']
    if n<=5 or not isinstance(k,int) or k<1: raise ValueError('invalid target')
    if record['indices']=='both positive': low=1
    elif record['indices']=='both nonnegative, including zero':low=0
    else: raise ValueError('invalid index range')
    target='sun-prime-plus-pell-plus-twice-pell' if k==2 else 'NON_TARGET_SOFTWARE_CONTROL'
    if record['target']!=target:raise ValueError('target mismatch')
    listed=list(map(int,record['pell_values'])); end=low+len(listed)
    if [pell(i) for i in range(low,end)]!=listed or listed[-1]>n or not(pell(end)==int(record['first_omitted_pell'])>n):raise ValueError('Pell coverage')
    expected={n-a-k*b for a in listed for b in listed if n-a-k*b>2 and (n-a-k*b)%2}
    if len(expected)!=record['eligible_distinct_shifts']:raise ValueError('shift count')
    accounted=set()
    for item in record['compositeness_certificates']:
        q=n-int(item['shift']);typ=item['kind']
        if typ=='proper_divisor':
            d=item['divisor'];ok=1<d<q and q%d==0
        elif typ=='fermat_witness':
            a=item['base'];r=int(item['residue']);ok=q>=3 and gcd(a,q)==1 and pow(a,q-1,q)==r and r!=1
        else:ok=False
        if not ok or q in accounted or q not in expected:raise ValueError('invalid witness')
        accounted.add(q)
    missing={int(item['prime_or_uncertified_integer']) for item in record['unresolved']}
    if len(missing)!=len(record['unresolved']) or any(n-int(item['shift'])!=int(item['prime_or_uncertified_integer']) for item in record['unresolved']):raise ValueError('invalid unresolved row')
    if (expected-accounted)!=missing:raise ValueError('coverage failure')
    status='UNCERTIFIED_NOT_A_COUNTEREXAMPLE_CLAIM' if missing else 'EXACT_COUNTEREXAMPLE_CERTIFICATE'
    if record['status']!=status:raise ValueError('invalid status')
    return {'source':target,'integer':n,'index_min':low,'eligible':len(expected),'proved_composite':len(accounted),'unresolved':len(missing),'status':status}

if __name__=='__main__':
    p=ArgumentParser();p.add_argument('records',type=Path,nargs='+')
    for path in p.parse_args().records:print(verify(loads(path.read_text())))
