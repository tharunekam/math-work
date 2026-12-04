"""A unit minor constant in the gain m across the remaining cycle path."""
from itertools import combinations,product
import json
from split_exchange_certificate import det


def columns(y,w,hp,hm,m):
    return [(0,1,2,y),(0,1,-2,-1-w),(1,0,2,1),(1,0,-2,-y-w),
            (0,m,1,hp),(0,-m,1,hm),(1,2,0,0),(1,-2,0,0),(1,m,0,0),(1,-m,0,0)]


def run():
    cases=[]
    for bits in product((0,1),repeat=4):
        # m only occurs in row p, so every minor is an affine polynomial in m.
        c0=columns(*bits,0)
        c1=columns(*bits,1)
        for choice in combinations(range(10),4):
            d0=det([c0[i] for i in choice])
            d1=det([c1[i] for i in choice])
            if abs(d0)==1 and d1==d0:
                cases.append(dict(bits=bits,columns=choice,det_at_zero=d0,det_at_one=d1))
                break
        else:
            raise AssertionError(bits)
    return dict(order=['G+','G-','A+','A-','H+','H-','B+','B-','C+','C-'],cases=cases)


if __name__=='__main__':
    print(json.dumps(run(),indent=2))
