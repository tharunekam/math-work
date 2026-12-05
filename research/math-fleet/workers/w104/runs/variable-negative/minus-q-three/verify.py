"""Recompute every original x^(-q-3) derivative and the trace-one cover."""
from pathlib import Path
import json, runpy
P=Path(__file__).resolve().parent
root=P.parent
base=next(v for v in [root/'seven-minus-q',root/'seven-q-minus-one'] if v.is_dir())
arithmetic=runpy.run_path(str(base/'verify.py'))['arithmetic']
def main():
    seen=set()
    for line in (P/'witnesses.txt').read_text().splitlines():
        mm,ll,rr,trial,*data=line.split();m,low,r=int(mm),int(ll),int(rr,16)
        assert m not in seen and m%2==1 and len(data)==12
        q=1<<m;mul,pow=arithmetic(m,low);A=mul(r,r)^r^1
        cs=set();points=set()
        for i in range(0,12,4):
            c,n,a,t=[int(x,16) for x in data[i:i+4]]
            u=n^c
            assert 1<c<q and c not in cs and t==c^1 and 0<a<q and 0<n<q and u
            cs.add(c)
            assert pow(mul(n,u),3)==mul(pow(t,2),pow(n,3)^pow(u,3))
            assert mul(pow(n,2),pow(u,6))==mul(pow(t,4),mul(A,pow(u,6))^1^pow(u,3))
            assert mul(a,a)^mul(a,t)^mul(t,t)==n
            x=a+(t<<m);points.update([x,x^1])
        assert len(points)==6
        assert all(pow(x,q*q-1-q-3)^pow(x^1,q*q-1-q-3)==q+(r^1) for x in points)
        seen.add(m)
    for line in (P/'small.txt').read_text().splitlines():
        m,low,y,*xs=map(int,line.split());q=1<<m;mul,pow=arithmetic(m,low)
        pts={v for x in xs for v in (x,x^1)};assert m not in seen and len(pts)==6
        assert all(pow(x,q*q-1-q-3)^pow(x^1,q*q-1-q-3)==y for x in pts);seen.add(m)
    assert seen==set(range(7,78,2)) and (1<<75)>=((6*12)**3)**4
    print(json.dumps(dict(odd_half_degrees=sorted(seen),prime_descent_half_degree=73,verified_original_inputs=6*len(seen),degree_bound=(6*12)**3,eventual_from=75),indent=2))
if __name__=='__main__':main()
