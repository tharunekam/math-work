"""One good finite noncube value certifies each individual rational-family obstruction."""
from itertools import product
from moving_1416_genus import seed,multiply,addition


def test():
    controls={(0,0,0),(1,0,0),(0,1,0)}
    candidates=set(product(range(-4,5),repeat=3))-controls
    for p in [43,67,79,97,109,127,139]:
        initial=len(candidates)
        witnesses={}
        for t in range(p):
            data=seed(t,p)
            if not data:continue
            P,Q1,Q2,K,D=data
            den=pow(Q1[1]-P[1],-1,p)
            values=[[multiply(S,k,p) for k in range(-4,5)] for S in K]
            for idx in list(candidates):
                R=P
                for a,ks in zip(idx,values):R=addition(R,ks[a+4],p)
                if R is None or R[1]==P[1]:continue
                f=(R[1]-P[1])*den%p
                if pow(f,(p-1)//3,p)!=1:
                    candidates.remove(idx)
                    witnesses[idx]=(p,t,f)
        print('p',p,'excluded',initial-len(candidates),'remaining',len(candidates))
        if not candidates:break
    assert not candidates


if __name__=='__main__':
    test()
