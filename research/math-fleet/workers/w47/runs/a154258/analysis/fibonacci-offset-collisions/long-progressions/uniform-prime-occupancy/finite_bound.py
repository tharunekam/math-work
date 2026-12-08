"""Compute a spacing-independent upper bound on the positions occupied by a single original prime."""
from math import ceil
import json

def index_lengths(scale):
    # F_(i+h)/F_i >= F_(3+h)/2 for every i>=2. Endpoints at the top are open.
    f,g=2,3
    ordinary=squared=0
    while f < 2*scale:
        ordinary+=1
        squared+=int(f*f < 4*scale)
        f,g=g,f+g
    return ordinary,squared

def maximum_pairs(m,n,mode):
    result=0
    for a in range(3):
        es=sum((a+i)%3==0 for i in range(m))
        for b in range(3):
            et=sum((b+i)%3==0 for i in range(n))
            both_odd=(m-es)*(n-et)
            mixed=es*(n-et)+(m-es)*et
            result=max(result,{"all":both_odd+mixed,"even":both_odd,"odd":mixed}[mode])
    return result

def bounds(length):
    assert length>=1
    m,n=index_lengths(2*length)
    high_m,high_n=index_lengths(4)
    far=high_m*(n+1)+high_n*(m+1)
    rows={}
    for mode in ("all","even","odd"):
        near=maximum_pairs(m,n,mode)+m+n+2
        bound=min(length,max(near,far))
        rows[mode]={"near":near,"far":far,"at_most":bound,
                    "distinct_primes_if_all_represented":(length+bound-1)//bound}
    return {"length":length,"ordinary_indices":m,"square_indices":n,"parities":rows}

if __name__=="__main__":
    print(json.dumps([bounds(k) for k in [7,64,256,1024,10000,1000000,10**9,10**12,10**18,10**30,10**100]],indent=2))
