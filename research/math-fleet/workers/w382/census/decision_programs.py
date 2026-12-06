"""Attach verified interval partitions to each leaf of the original physical case tree."""
from functools import lru_cache
widths={1:1,4:3,5:4,7:5,12:8,14:9,16:10,18:11,20:12,22:13,23:14}
whole=(1<<45)-1

def forced(w):
    result=0
    for d in range(1,30):
        r1,r2,r3=w>>d,w>>(2*d),w>>(3*d)
        l1,l2,l3=w<<d,w<<(2*d),w<<(3*d)
        result |= (r1&r2&r3)|(l1&r1&r2)|(l2&l1&r1)|(l3&l2&l1)
    return result

@lru_cache(maxsize=65536)
def partition(available):
    cost=[0]+[46]*45;cut=[0]*46
    for a in range(45):
        for n,upper in widths.items():
            if a+n>45: break
            b=min(upper,((available>>a)&((1<<n)-1)).bit_count())
            if cost[a]+b<cost[a+n]:
                cost[a+n]=cost[a]+b;cut[a+n]=n
    parts=[];j=45
    while j:
        n=cut[j];assert n;parts.append(n);j-=n
    return cost[-1],tuple(reversed(parts))

def certificate(fixed,upper,program):
    position=0
    def consume(known,excluded):
        nonlocal position
        v=ord(program[position])-48;position+=1
        if v==0:
            available=whole & ~((excluded|forced(known))>>45)
            limit,parts=partition(available)
            assert limit<=upper,(fixed,limit,upper)
            return parts
        assert 1<=v<=45
        j=44+v
        return [j,consume(known,excluded|1<<j),consume(known|1<<j,excluded)]
    root=consume(fixed,0);assert position==len(program)
    return root
def show_term(tree):
    if isinstance(tree,tuple): return '(.leaf ['+','.join(map(str,tree))+'])'
    j,no,yes=tree
    return f'(.split {j} {show_term(no)} {show_term(yes)})'
