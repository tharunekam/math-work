"""Exact weighted-bin certificate for the universal height-five corridor."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import ceil, comb
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
AUDIT = HERE.parent / 'audit'
if not AUDIT.is_dir():
    AUDIT = HERE.parent.parent / 'publication-audit'
ROOM4 = {int(i): Fraction(v) for i,v in json.loads((AUDIT/'height4-tight-room.json').read_bytes())['room'].items()}
ROOM3 = {7:483,8:342,9:252,10:200,11:166,12:149,13:141,14:129,15:122,16:119,17:117,18:116}

# s, exponent specifying W=2^(s−e)+1, bin size, shift, mask positions, reserve in thousandths.
STAGES = [
    (15,4,8192,4096,15,900),(16,4,8192,4096,16,900),(17,6,19093,9546,17,900),
    (18,6,19093,9546,17,900),(19,6,16384,8192,17,900),(20,6,19093,0,17,900),
    (21,8,16384,8192,17,900),(22,6,19093,0,17,900),(23,8,19093,0,17,900),
    (24,8,19093,0,17,900),(25,6,32768,16384,17,900),(26,6,32768,16384,17,900),
    (27,6,32768,0,17,900),(28,5,65536,0,20,900),(29,5,65536,0,20,900),
    (30,6,65536,0,20,900),(31,6,65536,0,20,900),(32,6,65536,0,20,900),
    (33,6,131072,0,20,900),(34,7,131072,0,20,900),(35,8,131072,0,20,900),
    (36,8,131072,0,20,900),(37,8,262144,0,20,900),
]


def bitmap(values):
    vals = list(values)
    a = bytearray(max(vals,default=0)//8+1)
    for x in vals:
        a[x//8] |= 1 << (x%8)
    return int.from_bytes(a,'little')


@cache
def actual_residuals(s):
    power = [1 << i for i in range(s+1)]
    current = {0}
    for _ in range(4):
        current.update(x+p for x in tuple(current) for p in power)
    return sorted(current)


def prohibited_count(s,bits,milli,d):
    B = 1 << s
    pows = [1 << i for i in range(bits)]
    limit = 1 << bits
    low_mask = (1<<d)-1
    banned = 0
    for k in range(1,5):
        vals = [sum(v) for j in range(k+1) for v in combinations(pows,j)]
        forward = bitmap(vals)
        reverse = bitmap(limit-v for v in vals)
        for digits in combinations(pows,k):
            total = 0
            for a,p in enumerate(reversed(digits),1):
                total += p
                j = s-(p.bit_length()-1)
                if (1<<a)*p>B:
                    break
                if a<=2:
                    continue
                if j<7:
                    break
                bill = ROOM3.get(j,116) if a==3 else ceil(1000*ROOM4[min(j,36)])
                if 1000*total+bill*B>=milli*B:
                    break
            else:
                banned |= (forward>>total)&low_mask
                banned |= (reverse>>(limit-total))&low_mask
    return (banned&~1).bit_count()


def bin_weights(s,W,d,shift):
    # The events describe every integer center, including centers before start.
    events = Counter()
    for v in actual_residuals(s):
        events[shift-v] += 1
        events[shift+W-v] -= 1
    xs = sorted(events)
    boundary = {}
    interior = Counter()
    level = 0
    for a,b in zip(xs,xs[1:]):
        level += events[a]
        if not level:
            continue
        left = a//d
        right = (b-1)//d
        boundary[left] = max(level,boundary.get(left,0))
        if right>left:
            boundary[right] = max(level,boundary.get(right,0))
            if right>left+1:
                interior[level] += right-left-1
    interior.update(boundary.values())
    return interior


def dual(s,e,d,shift,bits,milli):
    W = (1<<(s-e))+1
    K = 2*(d-1-prohibited_count(s,bits,milli,d))
    weights = bin_weights(s,W,d,shift)
    m = 64
    def scaled(p):
        value = K*p
        for b,n in weights.items():
            z = (m*b+p-1)//p
            value += n*(m*b*z-p*z*(z-1)//2)
        return value
    if K==0:
        p=0
        bound=sum(b*n for b,n in weights.items())
    else:
        lo,hi=1,m*max(weights)
        while hi-lo>6:
            a=lo+(hi-lo)//3
            b=hi-(hi-lo)//3
            if scaled(a)<=scaled(b):hi=b
            else:lo=a
        p=min(range(lo,hi+1),key=scaled)
        bound=scaled(p)//m
    assert bound<W,(s,W,bound)
    return [s,W,d,shift,bits,milli,K,p,m,bound]


def print_tail(s):
    # Universal unavailable signed weight <=8 shift, all powers unrestricted.
    # A residual carrying to a 2B bit originally consumed at least two coins.
    def charge(j):
        n=j+1
        M=sum(comb(n,i) for i in range(5))+sum(comb(n,i) for i in range(3))+1
        return 87381+15+2*M*M
    diffs=[charge(s+i) for i in range(9)]
    t=0
    while diffs:
        t+=diffs[0]
        diffs=[b-a for a,b in zip(diffs,diffs[1:])]
    return Fraction(2*t,1<<s)


if __name__=='__main__':
    rows=[dual(*r) for r in STAGES]
    tail=print_tail(38)
    room={38:tail+max(ROOM4[36],Fraction(116,1000))}
    for s,W,d,shift,bits,milli,*_ in reversed(rows):
        room[s] = Fraction(W+14,1<<s)+max(room[s+1],Fraction(milli,1000),ROOM4[min(s,36)],Fraction(ROOM3.get(s-1,116),1000))
    assert room[15]<Fraction(1308,1000)
    receipt={'status':'integer bin duals and physical-room recurrence, under local paper lemmas',
             'stageRows':rows,'fingerprintTail38':str(tail),'room':{str(k):str(v) for k,v in sorted(room.items())},'rootSolved':False}
    (HERE/'height5_corridor.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(len(rows),'exact gates; Gamma5(15) =',room[15],'tail38 =',tail)
