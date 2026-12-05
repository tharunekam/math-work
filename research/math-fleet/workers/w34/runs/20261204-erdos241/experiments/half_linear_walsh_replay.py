"""Replay the scalar inversion and the odd-amplitude Walsh step exactly."""
from itertools import product
from math import isqrt
import json

def scalar_tests():
    observations=0
    for m in range(5,5001,2):
        winners=[k for k in range(1,m+1,2) if k*abs(k*k-m+2)<m-3]
        from_interval=[k for k in range(3,isqrt(m)+4,2) if k*k-k+3<m<k*k+k+3]
        assert winners==from_interval and len(winners)<=1
        observations+=1
    return observations

def walsh_tests():
    data={}
    for v in [2,4,8,16]:
        accepted=0
        for signs in product((-1,1),repeat=v-1):
            t=[0,*signs]
            stride=1
            while stride<v:
                for i in range(v):
                    if i & stride: continue
                    x,y=t[i],t[i|stride]
                    t[i],t[i|stride]=x+y,x-y
                stride*=2
            # With any odd k, integral count differences require these congruences.
            if any((x-t[0]) % v for x in t): continue
            lo=min(t); high=sum(x>lo for x in t)
            assert set(t)=={lo,lo+v} and high in (1,v-1)
            accepted+=1
        assert accepted==(2 if v==2 else 2*v)
        data[str(v)]={'sign_vectors':2**(v-1),'integer_difference_cases':accepted}
    return data

if __name__=='__main__':
    print(json.dumps({'odd_cardinalities':scalar_tests(),'Walsh':walsh_tests()},sort_keys=True))
