"""Check gluing with every upper slot exposed, without choosing an upper wiring."""
import json
from pathlib import Path
from verify import HERE, PACKET, SMALL_IN, SMALL_OUT

def upper_slots(c):
    # Coordinates y=v-(n-C), so the high endpoint is y=C.
    frozen=[(8*j+a,8*j+b) for j in range(-64,1) for a,b in PACKET]
    window=set(range(-23,c+1))
    sources=sorted(window-{b for a,b in frozen})
    sinks=sorted(window-{a for a,b in frozen})
    assert min(sources+sinks)>=-5
    ups=[3+8*(-30+j) for j in range(6)]
    downs=[-240,-232,-224,-239,-231]
    starts=[*sources,*ups]
    ends=[*sinks,*downs]
    arcs=dict(frozen)
    wiring={}
    for idx,x in enumerate(starts):
        tag=('in',x) if idx<len(sources) else ('up',idx-len(sources))
        seen=set()
        while x not in ends:
            assert x not in seen
            seen.add(x)
            x=arcs[x]
        wiring[tag]=('out',x) if x in sinks else ('down',downs.index(x))
    assert len(set(wiring.values()))==len(ends)
    return sources,sinks,wiring

def rotate_down(idx,m):
    return (idx+m)%3 if idx<3 else 3+(idx-3+m)%2

def expose(t,c,m,low,structure):
    start_slots,end_slots,hi=structure
    off=t+8*m;n=off+c
    actual=[(t+8*j+a,t+8*j+b) for j in range(m+1) for a,b in PACKET]+[tuple(pair) for pair in low['edges']]
    graph=dict(actual);vertices=set(range(1,n+1))
    assert len(graph)==len(set(graph.values()))==len(actual)
    sources=vertices-set(graph.values());sinks=vertices-set(graph)
    assert sources==set(SMALL_IN)|{off+y for y in start_slots}
    assert sinks==set(SMALL_OUT)|{off+y for y in end_slots}
    covered=set()
    for x in sources:
        init=x
        while x not in sinks:
            assert x not in covered
            covered.add(x);x=graph[x]
        want=x
        if init in SMALL_IN:
            tag=('small',SMALL_IN.index(init))
        else:tag=('in',init-off)
        while True:
            kind,idx=tag
            if kind=='up' or kind=='in':
                tag=hi[tag]
            elif kind=='out':
                got=off+idx;break
            else:
                assert kind in ('small','down')
                entry=idx if kind=='small' else 4+rotate_down(idx,m)
                port=low['wiring'][entry]
                if port<3:
                    got=SMALL_OUT[port];break
                tag=('up',(port-3-m)%6)
        assert want==got
    assert covered==set(graph)

def main():
    cert=json.loads((HERE/'certificates.json').read_text())
    count=0
    for c in (24,45,64,97):
        high=upper_slots(c)
        for t,entries in cert.items():
            for m in range(3,9):
                for low in entries:
                    expose(int(t),c,m,low,high);count+=1
    print(f'Full upper-slot transfer and all finite graph components matched in {count} cases.')

if __name__=='__main__':main()
