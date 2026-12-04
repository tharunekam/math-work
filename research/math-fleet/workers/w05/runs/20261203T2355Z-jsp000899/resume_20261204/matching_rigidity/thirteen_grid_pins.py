"""Three old chord hits at distinct vertices characterize the thirteen-grid."""
from itertools import combinations, product
from math import isqrt

def run():
    prime,root=104729,2522
    assert all(prime%k for k in range(2,isqrt(prime)+1))
    assert root != 1 and pow(root,13,prime)==1
    anchors=[(pow(root,j,prime),pow(root,-j,prime)) for j in range(13)]
    old={(2-u-v)%prime for u,v in anchors[1:7]}
    assert len(set(anchors))==13 and len(old)==6 and 1 not in old
    tested=matched=0
    for (u0,v0),(u1,v1),(u2,v2) in combinations(anchors,3):
        A,B,C,D=v1-v0,u1-u0,v2-v0,u2-u0
        inverse=pow((A*D-B*C)%prime,-1,prime)
        for f,g,h in product(old,repeat=3):
            x=((f-g)*D-(f-h)*B)*inverse%prime
            y=(A*(f-h)-C*(f-g))*inverse%prime
            tested+=1
            if (x-u0)*(y-v0)%prime!=f:
                continue
            matched+=1
            assert (x,y) in anchors
    print('prime',prime,'order-13 root',root,'rank assignments',tested)
    print('three matching spokes',matched,'nongrid reductions',0)
    assert tested==61776 and matched==2860
if __name__=='__main__':
    run()
