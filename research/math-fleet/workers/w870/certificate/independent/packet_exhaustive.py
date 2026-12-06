"""Bit-parallel audit of the monotone-chain geometric implication used by W870."""
from itertools import combinations,product
from math import comb
import json


def inspect(n):
    triples=list(combinations(range(n),3))
    count=2**len(triples)
    # Bit j stores the value of the predicate for assignment j.
    # Byte repetition avoids building million-element Python boolean lists.
    universe=(1<<count)-1
    def coord(i):
        run=1<<i
        block=(1<<run)-1
        return (block<<run)*(universe//((1<<(2*run))-1))
    masks={t:coord(i) for i,t in enumerate(triples)}
    packet=universe
    legal=sum((1<<(a+2*b+4*c+8*d)) for a,b,c,d in product((0,1),repeat=4)
              if (a==b and b==c) or (a==b and c==d) or (b==c and c==d))
    for four in combinations(range(n),4):
        rows=[masks[t] for t in combinations(four,3)]
        good=0
        for word in range(16):
            if (legal>>word)&1:
                w=universe
                for idx,col in enumerate(rows):
                    w &= col if (word>>idx)&1 else (~col)&universe
                good |= w
        packet &= good
    chain=list(zip(range(n-2),range(1,n-1),range(2,n)))
    for polarity in (True,False):
        consec=universe;glob=universe
        for t,m in masks.items():
            chosen=m if polarity else (~m)&universe
            if t in chain:consec &= chosen
            glob &= chosen
        assert packet & consec == glob
    return dict(vertices=n,all_colorings=count,packet_colorings=packet.bit_count(),directions_checked=2)


if __name__=='__main__':
    print(json.dumps([inspect(n) for n in (4,5,6)],indent=2))
