#!/usr/bin/env python3
"""Research: does an elementary majorizing transfer reduce RHS/LHS ratio?

This tests a proposed sufficient structural rule, not the original conjecture.
"""
import argparse,json,sys
from functools import lru_cache
from math import comb
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'structural'))
from transport import partitions


def binom(n,k):return comb(n,k) if 0<=k<=n else 0


@lru_cache(None)
def parts(n,shape):
    k=2*n-2
    dp=[0]*(k+1);dp[0]=1
    for b in shape:
        ndp=[0]*(k+1)
        for u,value in enumerate(dp):
            if value:
                for c in range(k-u+1):ndp[u+c]+=value*comb(k-u,c)*binom(n*c,b)
        dp=ndp
    left=(1<<n)*sum(dp)
    right=0
    for s in range(n):
        b=2*(n-1-s)
        dp=[1,1]+[0]*(n-1)
        for a in shape:
            low,high=binom(b,a),binom(b+2*n,a)
            dp=[low*dp[j]+(high*dp[j-1] if j else 0) for j in range(n+1)]
        right+=(2 if s==0 else 1)*dp[s]
    return left,n**k*right


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--dimensions',nargs='+',type=int,required=True)
    p.add_argument('--max-degree',type=int,default=30);p.add_argument('--output',required=True)
    args=p.parse_args();result=[]
    for n in args.dimensions:
        for d in range(2,min(args.max_degree,2*n*(n-1))+1):
            tested=0;obstruction=None
            for short in partitions(d,length=n-1):
                beta=short+(0,)*(n-1-len(short));left,right=parts(n,beta)
                for j in range(1,n-1):
                    if not beta[j]:continue
                    for i in range(j):
                        alpha=list(beta);alpha[i]+=1;alpha[j]-=1;alpha=tuple(sorted(alpha,reverse=True))
                        al,ar=parts(n,alpha);tested+=1
                        if ar*left>right*al:
                            obstruction={'beta':beta,'alpha':alpha,
                              'beta_left':left,'beta_right':right,'alpha_left':al,'alpha_right':ar}
                            break
                    if obstruction:break
                if obstruction:break
            row={'n':n,'degree':d,'transfers_checked':tested,'ratio_nonincreasing':obstruction is None}
            if obstruction:row['obstruction']=obstruction
            result.append(row);print(json.dumps(row),flush=True)
            Path(args.output).write_text(json.dumps(result,indent=2)+'\n')
            if obstruction:break
