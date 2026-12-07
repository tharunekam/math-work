from math import factorial,prod
import json
def verify():
    cases=0
    real_survivors=0
    sides=[0,0]
    for A in range(5,11):
        K=1<<A
        for g in range(20,min(K,62),2):
            n=factorial(g-1); V=(n&-n).bit_length()-1
            for ell in range(2,66,2):
                r=g+ell; y=min(K,r-4)
                for v in sorted({r-4,r,r+12,K-2,K,K+2,3*K}):
                    t=v+r
                    if t>2*v+5: continue
                    for a,b in ((0,2),(2,0)):
                        H=V+a-1
                        num=(1<<H)*K*prod(range(K+v+g,K+t))
                        den=prod(range(v+b+1,t+a+1))
                        upper_num=(1<<g)*K*(4*K)**ell
                        upper_den=y**(g+ell-2)
                        assert num*upper_den <= upper_num*den
                        cases+=1
                        sides[int(v>=K)]+=1
                        if 8*num>den:
                            assert y**(g+ell-2)<(1<<(g+3))*K*(4*K)**ell
                            real_survivors+=1
    return {'exactFactorialComparisons':cases,'vBelowK':sides[0],
            'vAtOrAboveK':sides[1],'aboveOneEighth':real_survivors}
if __name__=='__main__':
    print(json.dumps(verify(),indent=2))
