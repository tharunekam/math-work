"""Check finite ring waiting times against direct Rule 30 evolution."""
from collections import Counter
from itertools import product
import json, sys

def step(state, n):
    """Bit j is spatial site j modulo n."""
    mask = (1 << n) - 1
    left = ((state << 1) | (state >> (n-1))) & mask
    right = ((state >> 1) | (state << (n-1))) & mask
    return left ^ (state | right)

def waiting_template(state, n):
    if state & 1:
        return 0
    if state == 0:
        return None
    d = (state & -state).bit_length()-1
    for i in range(2*n+1):
        wanted = i == d or (i>d and i%2==1)
        if ((state >> ((-i)%n)) & 1) != wanted:
            return i
    return None

def census(n):
    out = Counter()
    white = Counter()
    witness = {}
    for initial in range(1 << n):
        state = initial
        wait = None
        for age in range(2*n+1):
            if state & 1:
                wait=age
                break
            state=step(state,n)
        other=initial
        first_white=None
        for h in range(n+1):
            if not (other&1):
                first_white=h
                break
            other=step(other,n)
        white[first_white]+=1
        expect=waiting_template(initial,n)
        assert wait==expect, (n,initial,expect,wait)
        if wait is None:
            assert state==initial
        out[wait]+=1
        witness[wait]=initial
    exceptional=n//2 if n%2==0 else 2*((n+1)//4)+1
    for age in range(n):
        expected=2**(n-1-age)
        assert out[age]==expected-(age==exceptional)
        assert white[age]==expected
    assert out[n]==(n%2==1 and exceptional<n) and out[None]==1+(n%2==0)
    assert white[n]==(n%2==1) and white[None]==(n%2==0)
    longest=max(t for t in out if t is not None)
    if n>=4:
        assert longest==n-(n%2==0)
        assert out[None]==1+(n%2==0)
    return {'n':n,'histogram':[out[i] for i in range(longest+1)],'infinite':out[None],
            'longest':longest,'extremal':witness[longest]}

if __name__=='__main__':
    print(json.dumps([census(n) for n in range(1, int(sys.argv[1]) +1)],indent=2))
