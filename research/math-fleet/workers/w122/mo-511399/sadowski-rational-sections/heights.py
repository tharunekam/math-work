from surface import *
from fractions import Fraction as F
from functools import lru_cache
import json
@lru_cache(maxsize=None)
def height(p):
    q=mul(p,4)
    if q is None:return F(0)
    u=A*q[0];dn=u.numer.degree();dd=u.denom.degree()
    return F(4+dd+max(0,dn-dd-4),16)
if __name__=='__main__':
    H=[[height(p) if i==j else (height(add(p,q))-height(p)-height(q))/2 for j,q in enumerate(P)] for i,p in enumerate(P)]
    print(H,flush=True);M=S.Matrix(H);print('rank',M.rank(),'kernel',M.nullspace(),flush=True)
    for i,p in enumerate(P):
        u=A*mul(p,4)[0];pole=u.numer.degree()-u.denom.degree()-4
        v=A*mul(p,4)[1]
        print(i,'pole',pole,'u leading',u.numer.LC/u.denom.LC,'v leading',v.numer.LC/v.denom.LC)
