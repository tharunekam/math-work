"""Reindex the RUP dependency cone, checking every unit step in independent Python."""
from pathlib import Path
from generate import clauses
import json


def mask(row):
    return sum(1 << (2*(abs(v)-1) + (v>0)) for v in set(row))


def load_trace(path, perm=None):
    base=clauses()
    if perm is None: perm=list(range(len(base)))
    derived={}
    end=None
    for line in Path(path).read_text().splitlines():
        w=line.split()
        if not w or w[1]=='d': continue
        i=int(w[0]);nums=list(map(int,w[1:]))
        n=nums.index(0);row=nums[:n];hints=nums[n+1:-1]
        if nums[-1]!=0 or not hints or min(hints)<=0: return None
        derived[i]=(row,hints)
        if not row: end=i;break
    if end is None:return None
    used=set(); pending=[end]
    while pending:
        i=pending.pop()
        if i<=len(base) or i in used:continue
        used.add(i);pending.extend(derived[i][1])
    remap={i+1:p for i,p in enumerate(perm)}
    cs=[mask(c) for c in base];refs=[]
    for i in sorted(used):
        row,hin=derived[i];r=mask(row);hs=[remap[h] for h in hin]
        # All bits in 'blocked' denote literals assumed false.
        blocked=r;used_hints=[]
        for h in hs:
            actual=cs[h] & ~blocked
            used_hints.append(h)
            if not actual: break
            if actual & (actual-1): return None
            bit=actual.bit_length()-1;blocked |= 1 << (bit^1)
        else: return None
        remap[i]=len(cs);cs.append(r);refs.append(used_hints)
    assert remap[end]==len(cs)-1 and cs[-1]==0
    return cs,refs


def emit(path,cs,hs):
    x={'base_count':966,'clauses':[hex(c) for c in cs],'hints':hs}
    Path(path).write_text(json.dumps(x,separators=(',',':'))+'\n')
