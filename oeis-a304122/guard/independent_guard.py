#!/usr/bin/env python3
"""Independent finite-certificate audit. No imports from search toolkit.
The trusted expected form and candidate range are supplied outside the packet.
Acceptance establishes only a finite nonrepresentation, not Lean verification.
"""
import argparse
import json

FIELDS=('base_a','base_b','scale','min_a','min_b')

def integer(x):
    if type(x) is not int:
        raise ValueError('expected exact integer')
    return x

def unique_object(entries):
    obj={}
    for k,v in entries:
        if k in obj:
            raise ValueError('duplicate JSON key: '+k)
        obj[k]=v
    return obj

def load(path):
    with open(path, encoding='utf-8') as f:
        return json.load(f,object_pairs_hook=unique_object)

def log_floor(base, bound):
    # Repeated division independently establishes the exact exponent bound.
    out=-1
    while bound:
        out+=1
        bound//=base
    return out

def verify(packet, expected, low, high, *, modulus=1, residue=0, max_pairs=1_000_000, max_bits=16384):
    A,B,c,a0,b0=map(integer,expected)
    low,high,modulus,residue,max_pairs,max_bits=map(integer,(low,high,modulus,residue,max_pairs,max_bits))
    if min(A,B)<2 or c<1 or min(a0,b0,low)<0 or high<low or not (0<=residue<modulus) or min(max_pairs,max_bits)<1:
        raise ValueError('invalid externally supplied domain')
    result=packet['result']
    if result['status']!='finite_certificate':
        raise ValueError('no finite certificate')
    n=integer(result['n'])
    if not low<=n<=high or n%modulus!=residue:
        raise ValueError('candidate violates external domain')
    if max(n.bit_length(),A.bit_length(),B.bit_length(),c.bit_length())>max_bits:
        raise ValueError('integer bit budget exceeded')
    form=dict(zip(FIELDS,expected))
    given=packet['config']['form']
    problem=result['finite']['problem']
    for k,v in form.items():
        if integer(given[k])!=v or integer(problem[k])!=v:
            raise ValueError('representation does not match externally expected form')
    if set(given)!=set(form) or set(problem)!=set(form)|{'n'} or integer(problem['n'])!=n:
        raise ValueError('unexpected problem fields or wrong n')
    rows=result['finite']['witnesses']
    if not isinstance(rows,list) or len(rows)>max_pairs:
        raise ValueError('witness list invalid or too large')
    bound=(n-2)//c
    amax=log_floor(A,max(0,bound-1))
    bmax=log_floor(B,max(0,bound-1))
    if max(0,amax-a0+1)*max(0,bmax-b0+1)>max_pairs:
        raise ValueError('bounding rectangle exceeds resource budget; no verdict')
    # This intentionally does not rely on supplied search counts, ordering,
    # residue families, squarefree tests, CRT, or the toolkit's pair generator.
    witnesses={}
    for w in rows:
        if set(w)!={'a','b','kind','d'}:
            raise ValueError('unexpected witness fields')
        a,b,d=map(integer,(w['a'],w['b'],w['d']))
        if not a0<=a<=amax or not b0<=b<=bmax or d<2 or (a,b) in witnesses:
            raise ValueError('invalid or repeated witness key')
        witnesses[a,b]=(w['kind'],d)
    counts={'square':0,'composite':0}
    for a in range(a0,amax+1):
        for b in range(b0,bmax+1):
            t=pow(A,a)+pow(B,b)
            p=n-c*t
            if p<2:
                continue
            if (a,b) not in witnesses:
                raise ValueError(f'missing pair ({a},{b})')
            kind,d=witnesses.pop((a,b))
            if kind=='square':
                quotient,rem=divmod(t,d*d)
                valid=rem==0 and quotient>=1
            elif kind=='composite':
                quotient,rem=divmod(p,d)
                valid=rem==0 and quotient>=2
            else:
                valid=False
            if not valid:
                raise ValueError(f'invalid divisor for pair ({a},{b})')
            counts[kind]+=1
    if witnesses:
        raise ValueError('witnesses outside admissible pairs')
    return {'accepted':True,'n':n,'form':form,'pairs':sum(counts.values()),**counts,
            'external_domain':{'low':low,'high':high,'modulus':modulus,'residue':residue}}

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('packet');ap.add_argument('--form',nargs=5,type=int,required=True,metavar=('A','B','C','A0','B0'))
    ap.add_argument('--low',type=int,required=True);ap.add_argument('--high',type=int,required=True)
    ap.add_argument('--modulus',type=int,default=1);ap.add_argument('--residue',type=int,default=0)
    a=ap.parse_args()
    try:
        print(json.dumps(verify(load(a.packet),a.form,a.low,a.high,modulus=a.modulus,residue=a.residue),sort_keys=True))
        return 0
    except (ValueError,KeyError,TypeError,OSError,OverflowError,AttributeError) as e:
        print(json.dumps({'accepted':False,'error':str(e)},sort_keys=True));return 1

if __name__=='__main__':
    raise SystemExit(main())
