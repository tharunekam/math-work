"""Check all smaller positive inputs for the same finite list of all-square anchors."""
from math import prod,gcd,isqrt
from pathlib import Path
import json
D=Path(__file__).resolve().parent
def run(M=60,T=10):
    tested=0;anchors=0;hits={};largest=0
    for t in range(1,T+1):
        for m in range(2,M+1):
            for n in range(1,m):
                if (m+n)%2==0 or gcd(m,n)>1:continue
                roots=[abs(m*m-2*m*n-n*n),m*m+n*n,abs(m*m+2*m*n-n*n)]
                vals=[(t*r)**2 for r in roots];a,b,c=vals
                if min(a,c)<=1:continue
                h=gcd(a-1,b-a)
                if h<2:continue
                abc=tuple(sorted((z-1)//h for z in vals))
                aa,bb,cc=abc;xx=[]
                for x in range(1,h):
                    val=(aa*x+1)*(bb*x+1)*(cc*x+1)
                    if isqrt(val)**2==val:xx.append(x)
                tested+=h-1;anchors+=1;largest=max(largest,h)
                if xx:hits.setdefault(abc,set()).update([*xx,h])
    return dict(M=M,T=T,anchors=anchors,smaller_input_checks=tested,max_anchor=largest,models=[dict(abc=a,x=sorted(v))for a,v in sorted(hits.items(),key=lambda kv:(-len(kv[1]),kv[0]))])
if __name__=='__main__':
    r=run();(D/'anchor-gaps.json').write_text(json.dumps(r,indent=2)+'\n');print(r)
