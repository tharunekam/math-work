"""Generate coordinate-checked oblong squares from the published imperfect-square catalogue."""
import argparse
import gzip,json
from math import gcd
import numpy as np
import sympy as sp
from scipy.linalg import qr
from periodic_networks import periodic_network
import re
from hashlib import sha256
from urllib.request import Request,urlopen
from collections import Counter
from lift import axis_segments
from bouwkamp import decode

DIGEST={"13":"bcd881dccb4d10cd71f1532410f6f8ffa479d4d59d0f41eeaf8a1f0a9caecc33","15":"f7329ffcf2fa5c24a0c20d080535fc147f41dfbcf1e794d3b1fb98eaa8df0c66","16":"f0308690d9f91af513e9247f2c93f49379082881daaf18a63e1403bb436473f5","17":"fcae31ff72511a6ae4455f82c5f4dc3416c23beda2c6a96c2e32e293a2c51298","18":"305597412de26bd7b8cf062b7c08814809ac0df84197f47c6aeb1f4945c34fe4","19":"57547a6bf98dda9890d2891615403cc1fa904101ebb2a333c8ffa29fb385f7ce","20":"290d03731eb7c4a01e4b15809906f1c2f6a463239c12fbd96eb450c1004a8b79","21":"ab928cfbd509dd33eb66013ade1dfcd9791f297832491948a1904b9e0c2d0cbf","22":"0b450316d7c78c5249699d2c77594c8153ab28ededaa90dd92f460176841ddb6","23":"bc7a370d4239e2a12edc88ada870898924de779dd8c52711902ed401e6406780","24":"a65e30ad49d247ee0fd4d58706e8ace0822fa949061909eda6329cd146873af1"}

def source(order):
    url=f'https://www.squaring.net/sq/ss/siss/o{order}/o{order}siss.bkp'
    data=urlopen(Request(url,headers={'User-Agent':'W101 formal mathematics'}),timeout=45).read()
    if sha256(data).hexdigest()!=DIGEST[str(order)]:raise ValueError(url)
    for i,line in enumerate(data.decode().splitlines(),1):
        before=line.split('*')[0].strip()
        if '(' in before:
            w=before.split();head=before[before.index('('):];side=int(w[1])
        else:
            dims,sizes=before.split('  ',1)
            side=int(dims.split()[1]);head=''.join('('+','.join(v.split())+')' for v in sizes.split('  ') if v.strip())
        _,w,h,g=decode(f'Order {order}, {side} by {side}: {head}')
        yield i,side,g

def contact(g,side):
    seen=set()
    for xfree,yfree in ((True,True),(True,False),(False,True),(False,False)):
        X,xx=axis_segments(side,g,0,xfree);Y,yy=axis_segments(side,g,1,yfree)
        if xx+yy-4!=len(g)-1:continue
        ribs=tuple((X[2*i],X[2*i+1],Y[2*i],Y[2*i+1]) for i in range(len(g)))
        if ribs in seen:continue
        seen.add(ribs)
        yield ribs,xx-2,yy-2,None,None
def cut_coefficients(g,topo):
    ribs,nx,ny=topo[:3];m=len(g);dim=nx+ny
    d=np.zeros((m,dim+1),dtype=int);eye=np.eye(dim+1,dtype=int);z=np.zeros(dim+1,dtype=int)
    X=[z,*eye[:nx],eye[-1]];Y=[z,*eye[nx:nx+ny],eye[-1]]
    for i,(l,r,b,t) in enumerate(ribs):d[i]=X[r]-X[l]-(Y[t]-Y[b])
    if dim != m-1:
        raise ValueError('Enumerator requires one independent side balance.')
    basis=list(map(int,qr(d[:,:dim].T,pivoting=True,mode="economic")[2][:dim]));tail=next(i for i in range(m) if i not in basis)
    A=sp.Matrix(d[basis,:dim])
    M,D=A.to_DM().inv_den();C=M.to_Matrix();den=int(D)
    if den<0:den=-den;C=-C
    assert C*A==den*sp.eye(dim)
    last=sp.Matrix([list(d[tail,:dim])]);lb=list(last*C)
    L=[0]*m;L[tail]=-den
    for i,x in zip(basis,lb):L[i]=int(x)
    gg=gcd(*L);L=[v//gg for v in L];b=list(map(int,d[:,-1]));c=sum(x*y for x,y in zip(L,b))
    if c<0:c=-c;L=[-v for v in L]
    assert sp.Matrix([L])*sp.Matrix(d[:,:dim])==sp.zeros(1,dim)
    return topo,basis,b,C,den,L,c


def generate(cap):
    result={}
    for order in (13,15,16,17,18,19,20,21,22,23,24):
        stats=Counter()
        for i,side,g in source(order):
            if order>=21 and side>58:continue
            for topo in contact(g,side):
                t=cut_coefficients(g,topo)
                if t[-1]:continue
                for mask,square,geometry in periodic_network(t,cap,stats):
                    result.setdefault(mask,(square,[order,i],geometry))
        print(json.dumps({"order":order,"inventories":len(result),"counts":stats}),flush=True)
    return result

if __name__=="__main__":
    parser=argparse.ArgumentParser();parser.add_argument("--cap",type=int,default=76)
    parser.add_argument("--out",required=True);args=parser.parse_args()
    with gzip.open(args.out,"wt",encoding="utf8") as dest:
        for m,(s,meta,g) in generate(args.cap).items():
            print(json.dumps([str(m),s,meta,g],separators=(",",":")),file=dest)
