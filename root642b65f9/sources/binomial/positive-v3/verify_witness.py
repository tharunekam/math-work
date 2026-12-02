#!/usr/bin/env python3
"""Verify the original disjoint signed-index certificate for n=147 using standard Python."""
import json
from math import comb
from pathlib import Path

def fib(n):
    if n == 0:
        return (0,1)
    a,b=fib(n//2)
    c,d=a*(2*b-a),a*a+b*b
    return (c,d) if n%2==0 else (d,c+d)

def main():
    if not __debug__:
        raise SystemExit('Run with Python assertions enabled.')
    parent=Path(__file__).resolve().parent
    data=json.loads((parent/'row147-witness51.json').read_bytes())
    n=data['n'];pos=data['positive_positions'];neg=data['negative_positions'];assert n==147
    assert len(pos)==len(set(pos))==data['positive_count'] and len(neg)==len(set(neg))==data['negative_count']
    assert set(pos).isdisjoint(neg) and all(0<=k<=n for k in pos+neg)
    row=[1]
    for i in range(n):row=[1]+[a+b for a,b in zip(row,row[1:])]+[1]
    assert row==[comb(n,k) for k in range(n+1)]
    p=sum(row[k] for k in pos);m=sum(row[k] for k in neg);T=fib(n)[0]
    assert p==data['positive_binomial_sum'] and m==data['negative_binomial_sum'] and p-m==data['difference']==T
    budget=(n+2)//3+2;assert len(pos)+len(neg)==data['cost']==data['conjectured_budget']==budget==51
    x=[0]*(n//2+1)
    for sign,ls in [(1,pos),(-1,neg)]:
        for k in ls:x[min(k,n-k)]+=sign
    assert x==data['folded_vector'] and sum(map(abs,x))==51 and max(map(abs,x))<=2
    assert sum((v+2)*5**k for k,v in enumerate(x))==data['base5_code']
    assert sum(v*row[k] for k,v in enumerate(x))==T
    rec=json.loads((parent/'pos-top120.jsonl').read_text().splitlines()[-1]);assert rec['witness']==x and rec['rank']==23
    print(json.dumps({'status':'verified','n':n,'positive_positions':len(pos),'negative_positions':len(neg),
                      'total_distinct_positions':len(pos)+len(neg),'conjectured_allowance':budget,'signed_sum':T}))
if __name__=='__main__':main()
