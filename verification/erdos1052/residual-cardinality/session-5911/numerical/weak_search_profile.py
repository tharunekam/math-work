"""Count calls and closed-interval members in ResidualFactorSearch6070.

At two slots, count the children arithmetically instead of visiting them;
each child contributes one terminal linear division or equality test. No
assumed odd-prime divisor pruning is used here. --solve visits every child.
"""
from argparse import ArgumentParser
from collections import Counter
from json import dumps
from pathlib import Path
from odd_token_search import exponent_limit, weak_prime

def profile(n,k,slots,solve=False):
    visits=Counter(); widths=Counter(); peak=Counter(); solutions=[]
    def count(t):
        if t<1: return 0
        whole,r=divmod(t,30)
        return 8*whole+sum(1 for a in (1,7,11,13,17,19,23,29) if a<=r)+int(t>=3)+int(t>=5)
    for a in range(k-1,exponent_limit(n,slots)+1):
        def rec(g,h,lo,s,prefix):
            visits[s]+=1
            if g==h:
                solutions.append((a,prefix));return
            if g>h: return
            gap=h-g
            if s==1:
                p,r=divmod(g,gap)
                if r==0 and p>=lo and weak_prime(p): solutions.append((a,prefix+[p]))
                return
            lo=max(lo,(g+gap-1)//gap);hi=s*h//gap-1
            width=max(0,hi+1-lo);widths[s]+=width;peak[s]=max(peak[s],width)
            if width and s==2 and not solve:
                visits[1]+=count(hi)-count(lo-1);return
            for p in range(lo+int(lo%2==0),hi+1,2):
                if (p==3 or p%3) and (p==5 or p%5): rec(g*(p+1),h*p,p+1,s-1,prefix+[p])
        rec((1<<(k-1))*((1<<a)+1),n*(1<<a),3,slots,[])
    result=dict(N=n,k0=k,slots=slots,calls_by_remaining=dict(visits),checks_by_remaining=dict(widths),max_interval_by_remaining=dict(peak))
    if solve: result['solutions']=solutions
    return result
if __name__=='__main__':
    p=ArgumentParser();p.add_argument('--solve',action='store_true');p.add_argument('--slots',type=int,default=5);p.add_argument('--output',type=Path);args=p.parse_args()
    rows=[profile(n,k,args.slots,args.solve) for n,k in [(41,6),(53,6),(31,5),(7,3)]]
    out=dumps(rows,indent=2)+'\n'
    if args.output: args.output.write_text(out)
    else: print(out,end='')
