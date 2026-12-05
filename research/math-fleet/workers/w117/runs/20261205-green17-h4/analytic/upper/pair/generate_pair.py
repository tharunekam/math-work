"""Split the 9+8 red two-band search into small, source-bound ordinary kernel reductions."""
from functools import cache
from pathlib import Path

@cache
def suffix(n,l,b,k):
    if k==0 or n<k:return 1
    return 1+suffix(n-1,l<<1,b>>1,k)+(0 if b&1 else suffix(n-1,(l<<1)|2,(b|l)>>1,k-1))
@cache
def budget(n,l,b,k):
    if n==0:return 1+(0 if k else suffix(23,l,b,8))
    if k==0:return 1+budget(n-1,l<<1,b>>1,0)
    if n<k:return 1
    return 1+budget(n-1,l<<1,b>>1,k)+(0 if b&1 else budget(n-1,(l<<1)|2,(b|l)>>1,k-1))
lines=[]
def emit(n,l,b,k):
    nodes=budget(n,l,b,k)
    if nodes<=300:proof='by decide +kernel'
    else:
        assert k and n>=k
        no=emit(n-1,l<<1,b>>1,k)
        if b&1:proof=f'pair_blocked {n-1} {l} {b} {k-1} (by decide) node{no}'
        else:
            yes=emit(n-1,(l<<1)|2,(b|l)>>1,k-1)
            proof=f'pair_join {n-1} {l} {b} {k-1} node{no} node{yes}'
    tag=len(lines)
    lines.append(f'private theorem node{tag} : front 8 {n} {l} {b} {k} = false := {proof}')
    return tag
k=emit(23,0,0,9)
s=['import FastPair','','namespace Green17Upper.Fast','set_option maxHeartbeats 0','set_option maxRecDepth 100000','']+lines+['',f'theorem no_nine_eight : front 8 23 0 0 9 = false := node{k}','','#print axioms no_nine_eight','end Green17Upper.Fast','']
Path('PairTable.lean').write_text('\n'.join(s))
print('search visits:',budget(23,0,0,9),'proof nodes:',len(lines))
