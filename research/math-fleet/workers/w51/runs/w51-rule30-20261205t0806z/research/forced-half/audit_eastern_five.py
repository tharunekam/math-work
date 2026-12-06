"""Exhaust all eastern seeds below each complete light-cone precision."""
import json

def census(phase,horizon):
    survivors=[]
    for initial in range(2**horizon):
        x=initial
        for t in range(horizon):
            wall=phase^(t&1)
            if not wall and x&1:
                break
            x=(2*x+wall)^(x|(x>>1))
        else:
            survivors.append(initial)
    return len(survivors),next(iter(survivors),None)

print(json.dumps({str(p):[census(p,h) for h in range(1,11)] for p in (0,1)}))
