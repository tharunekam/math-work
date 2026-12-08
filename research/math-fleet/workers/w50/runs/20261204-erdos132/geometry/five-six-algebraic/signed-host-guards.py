"""Discard a degenerate signed unit-circle host before building its compositum."""
import runpy
from flint import ctx
from pathlib import Path
from functools import cache

HERE = Path(__file__).resolve().parent
metadata = runpy.run_path(str(HERE/'phase-metadata.py'))['metadata']
PINS = [[(0,0),(1,0),(-1,0),(0,1),(0,-1)],[(0,0),(-1,0),(1,0),(-1,1),(0,1)]]

@cache
def forbidden(m):
    chords=[]
    for i,(a,b) in enumerate(PINS[m]):
        for c,d in PINS[m][:i]:
            p,q=a-c,b-d
            if (p,q)<(0,0): p,q=-p,-q
            if (p,q) not in chords: chords.append((p,q))
    assert len(chords)==6
    chars=set(chords)
    for i,(a,b) in enumerate(chords):
        for c,d in chords[:i]:
            chars.update([(a-c,b-d),(a+c,b+d)])
    return sorted(chars)

def _bound(model, fiber, interval):
    if not interval['tails']: return
    first=metadata(tuple(map(int,fiber['h'])))
    kept=[];cut=[]
    for case in interval['tails']:
        i,j,l,s=(case[k] for k in ['i','j','l','s'])
        q=fiber['seconds'][j]
        second=metadata(tuple(map(int,q['h'])))
        assert len(first)==len(fiber['firstRoots']) and len(second)==len(q['roots'])
        sign=lambda t:int(t>0)-int(t<0)
        relation=None
        for a,b in forbidden(model):
            x,y=first[i][abs(a)],second[l][abs(b)]
            si=x[2]*sign(a);sj=y[2]*sign(b)*s
            if x[:2]==y[:2] and si==-sj:
                relation={'binding':[i,j,l,s],'character':[a,b],'traceRoot':x[:2],'imaginarySigns':[si,sj]}
                break
        if relation is None: kept.append(case)
        else:cut.append(relation)
    if cut:
        interval['badHost']+=len(cut)
        interval['signedCharacterExclusions']=cut
        interval['tails']=kept

def sieve(model, fiber, interval):
    precision=ctx.prec
    try:
        _bound(model,fiber,interval)
    except ArithmeticError:
        # Without a separated signed conjugate, retain every original binding.
        pass
    finally:
        ctx.prec=precision
