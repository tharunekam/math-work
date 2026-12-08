"""Literal edge-color verification of the bilateral auxiliary-vertex formula."""
from itertools import combinations, product
import json

def color(u,v,h,private_tail,inside):
    if u>v:
        u,v=v,u
    tu,tv=u[0],v[0]
    pair=tu+tv
    if pair in {"AB","AS","BS"}:
        return ("private edge",u,v)
    if pair=="ST":
        return ("auxiliary tail",u) if private_tail else ("background",0)
    if pair=="SS":
        if inside==0:
            return ("background",0)
        return ("auxiliary pair",) if inside==1 else ("auxiliary pair",u,v)
    index={"TT":0,"AT":1,"BT":2,"AA":3,"BB":4}[pair]
    return ("background",min(index,h-1))

def run():
    subsets=dense=sparse=0
    for a,b in [(2,2),(2,3),(3,3)]:
      for k,h,tail,inside in product(range(4),range(1,6),range(2),range(3)):
        full=a*b+k*(a+b)+h+tail*k+(0 if inside==0 else int(k>=2) if inside==1 else k*(k-1)//2)
        vertices=[(label,i) for label,n in [("A",a),("B",b),("S",k)] for i in range(n)]
        # Two actual tail vertices witness every tail pair type, as in any infinite subset.
        for mask in range(1<<len(vertices)):
            chosen=[v for i,v in enumerate(vertices) if mask>>i&1]
            x,y,t=[sum(v[0]==tag for v in chosen) for tag in "ABS"]
            observed=len({color(u,v,h,tail,inside) for u,v in combinations(chosen+[("T",0),("T",1)],2)})
            F=h+tail*t+(0 if inside==0 else int(t>=2) if inside==1 else t*(t-1)//2)
            if min(x,y)>=2:
                assert observed==F+x*y+t*(x+y)==F+(x+t)*(y+t)-t*t
                dense+=1
            else:
                assert observed<=F+t+(t+1)*b
                sparse+=1
            if len(chosen)==len(vertices):
                assert observed==full
            subsets+=1
    print(json.dumps({"subsets":subsets,"two_or_more_per_class":dense,"small_class":sparse}))
if __name__=="__main__":
    run()
