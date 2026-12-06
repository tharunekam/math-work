"""Enumerate bounded-population GE2 frontiers using the sponsor's integer F and delta."""
import json
import sys

PAIRS = {(2,2),(2,4),(2,5),(3,3),(3,5),(4,5),(5,2),(5,3),(5,5)}


def step(q, kick):
    previous, age = divmod(q-10, 10)
    if not kick:
        return None if age == 9 else q+1
    gap = (age+1)//2
    if age%2!=1 or not 2<=gap<=5 or (previous and (previous+1,gap) not in PAIRS):
        return None
    return 10+10*(gap-1)


def evolve(y):
    return (y >> 1) ^ (y | (y << 1))


def search(cap):
    queue = [(0,10,False)]
    levels = []
    examined = 0
    while queue:
        m = len(levels)
        last = queue
        queue = []
        for low,q,black in last:
            for d in range(4):
                y = low + (d << (2*m))
                if y.bit_count()>cap:
                    continue
                examined += 1
                z = y
                for _ in range(2*m):
                    z = evolve(z)
                even = bool(z&1)
                odd = bool(evolve(z)&1)
                if not odd or (m==0 and even) or (m>0 and not (black or even)):
                    continue
                p = 10 if m==0 else step(q,not even)
                qnext = None if p is None else step(p,False)
                if qnext is not None:
                    queue.append((y,qnext,even))
        levels.append(len(queue))
    return {"population":cap,"first_empty_pairs":len(levels),"counts":levels,
            "tested_extensions":examined,"last_seeds":[str(y) for y,_,_ in last]}


if __name__=="__main__":
    print(json.dumps([search(int(x)) for x in sys.argv[1:]],indent=2))
