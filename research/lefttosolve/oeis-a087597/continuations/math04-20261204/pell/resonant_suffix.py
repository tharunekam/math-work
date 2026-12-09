"""Suffix obstructions for any infinite fixed-parameter crossed centered-root orbit."""
import argparse
import json


def middle_digits(k, length):
    u,v=5**k,2**(k-4)
    a,e,prev=5,0,5
    ten,five,two=10,25,2
    for n in range(1,length):
        # Five-adic compatibility at n+1, two-adic compatibility at n.
        cand=[]
        for d in range(10):
            b=a+d*ten
            f=e+abs(d-prev)*(ten//10)
            if (u*f-v*b)%five==0 and (u*f-v*b)%two==0:
                cand.append((b,f,d))
        assert len(cand)==1
        a,e,prev=cand[0]
        ten*=10
        five*=5
        two*=2
    return a


def inverse_suffix(k,limit):
    u=5**k
    a=middle_digits(k,limit+k+3)
    assert a%u==0
    z=a//u%10**(limit+3)
    assert z%2 and z%5
    c=(z*z-1)//8
    rows=[(d,0,d) for d in (0,1,5,6)]
    counts=[len(rows)]
    ten=10
    for n in range(1,limit):
        nxt=[]
        for m,e,prev in rows:
            for digit in range(10):
                a=m+digit*ten
                f=e+abs(digit-prev)*(ten//10)
                if n==1 and f%5 not in (0,1):
                    continue
                if (a+f+8*a*f-c)%ten==0:
                    nxt.append((a,f,digit))
        rows=nxt
        counts.append(len(rows))
        ten*=10
        if not rows:
            break
    return {'k':k,'limit':limit,'z_residue_12':z%10**12,'node_counts':counts,
            'residue_examples':[str(a) for a,_,_ in rows[:3]]}


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('k',type=int,nargs='+')
    parser.add_argument('--digits',type=int,default=80)
    a=parser.parse_args()
    print(json.dumps([inverse_suffix(k,a.digits) for k in a.k]))
