from math import isqrt
from collections import defaultdict

def unresolved_frontier(n, small, low, limit=9):
    full=(1<<n)-1
    total=n*(n+1)*(n+2)//3
    def groups(area,g,lo=16):
        if g==0:
            if area==0:yield ()
            return
        for s in range(lo,isqrt(area//g)+1,2):
            for rest in groups(area-s*s,g-1,s):yield (s,)+rest
    records={}
    complete=[]
    def visit(mask,sides,path,original):
        if mask.bit_count()<7*len(sides):return
        if not sides:
            if not mask:complete.append([original,path])
            return
        alternatives=[[(s,m) for m in small.get(s,()) if m&mask==m] for s in set(sides) if s<=40]
        bound=mask.bit_count()//len(sides)
        if bound<=limit:
            alternatives.append([(s,m) for s in set(sides) for m in low.get(s,())
                                 if m.bit_count()<=bound and m&mask==m])
        if not alternatives:
            key=(mask,sides)
            # The same residual is enough to decide every path leading to it.
            records.setdefault(key,[original,path])
            return
        for s,m in min(alternatives,key=len):
            if len(sides)==1 and m!=mask:continue
            rest=list(sides);rest.remove(s)
            visit(mask^m,tuple(rest),path+[(s,hex(m))],original)
    all_groups=0
    for g in range(2,n//7+1):
        for sides in groups(total,g):
            all_groups+=1;visit(full,sides,[],sides)
    return dict(n=n,side_tuples=all_groups,known_complete=complete,
                open=[(hex(m),s,original,path) for (m,s),(original,path) in records.items()])
