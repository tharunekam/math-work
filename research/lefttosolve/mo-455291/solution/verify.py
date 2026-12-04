"""Construct and independently check a reachable six-turn Savage Go cycle on a 41 by 12 grid.

Coordinates are zero based. A is physical White, B is physical Black.
Full moves establish maximality directly. All smaller-than-allowance turns
are verified by complete bounded cardinality enumeration with a chamber oracle.
"""
from collections import Counter, deque
from itertools import combinations
from pathlib import Path
import hashlib
import json

W,H=41,12
BOARD=frozenset((x,y) for y in range(H) for x in range(W))
def adjacent(v):
    x,y=v
    return tuple(p for p in ((x+1,y),(x-1,y),(x,y+1),(x,y-1)) if p in BOARD)
NEAR={v:frozenset(adjacent(v)) for v in BOARD}
def border(g):return set().union(*(NEAR[v] for v in g))-g
def groups(z):
    pending=set(z)
    while pending:
        v=pending.pop();q=[v];group={v}
        while q:
            x=q.pop();fresh=NEAR[x]&pending;pending-=fresh;group|=fresh;q.extend(fresh)
        yield frozenset(group)
def dead(stones,empties):
    return frozenset().union(*(g for g in groups(stones) if border(g).isdisjoint(empties)))
def list_xy(s):return sorted(y*W+x for x,y in s)
def bit(s):return hex(sum(1<<i for i in list_xy(s)))

def make():
    R={v for v in BOARD if v[0]<6}
    PA={(x,y) for x,y in R if (x==5 and y<6) or (x<5 and (y<3 or (x,y)==(4,3)))}
    PB={(x,y) for x,y in R if (x==5 and y>=6) or (x<5 and y>=9)}
    a={(3,3)};b={(0,8)};X=R-PA-PB-a-b
    territory={A:dict(core=set(),ordinary=set(),last=set(),interface=set()) for A in [False,True]}
    for row in range(2):
        for col in range(5):
            black=(row+col)%2==0;anchor=territory[black]
            u=6+7*col;v=6*row
            base={(u+i,v+j) for j in range(6) for i in range(7)}
            eyes={(u+i,v+j) for j in (1,3) for i in (1,3,5)}
            last={(u+1,v+1)}
            anchor['core']|=base-eyes;anchor['ordinary']|=eyes-last;anchor['last']|=last
            if col==0:anchor['interface']|=last
    B,A=territory[True],territory[False]
    black=B['core']|PB|X|b;white=A['core']|A['ordinary']|PA
    m=[a|A['interface'],
       PB|B['ordinary']|(A['last']-A['interface']),
       A['core']|X,b|B['interface'],
       PA|A['ordinary']|(B['last']-B['interface']),
       B['core']|X]
    assert (len(PA),len(PB),len(X),len(black),len(white))==(22,21,27,229,227)
    return (frozenset(black),frozenset(white),False,5),[frozenset(x) for x in m]

def admissible(state,placement):
    black,white,turn,q=state
    own,opp=(black,white) if turn else (white,black)
    empty=BOARD-own-opp
    assert placement<=empty and len(placement)<=q
    left=empty-placement;captured=dead(opp,left)
    if dead(own|placement,left|captured):return None
    win=bool(opp) and opp==captured
    nb,nw=(own|placement,opp-captured) if turn else (opp-captured,own|placement)
    return (frozenset(nb),frozenset(nw),not turn,1+len(captured)),captured,win

def legal_histogram(state):
    black,white,turn,q=state
    own,opp=(black,white) if turn else (white,black)
    empty=BOARD-own-opp;points=sorted(empty);order={v:1<<i for i,v in enumerate(points)}
    mask=lambda s:sum(order[v] for v in s)
    enemy=list(groups(opp))
    libs=[mask(border(g)&empty) for g in enemy]
    rules=[]
    for chamber in groups(BOARD-opp):
        rim=border(chamber);hits=sum(1<<i for i,g in enumerate(enemy) if not rim.isdisjoint(g))
        rules.append((mask(chamber&empty),hits))
    hist=Counter()
    checked=0
    for size in range(min(len(points),q)+1):
        for subset in combinations(range(len(points)),size):
            m=sum(1<<i for i in subset)
            captured=sum(1<<i for i,L in enumerate(libs) if L&m==L)
            if all(H&m!=H or kills&captured for H,kills in rules):hist[size]+=1
            checked+=1
    return checked,dict(sorted(hist.items()))

def explicit(state,p,trace,label):
    legal=admissible(state,p)
    assert legal is not None
    new,c,win=legal
    assert not win
    item=dict(phase=label,black=state[2],allowance=state[3],placed=len(p),captured=len(c),placement_mask=bit(p),capture_mask=bit(c))
    if len(p)<state[3]:
        checked,hist=legal_histogram(state)
        assert len(p)==max(hist)
        item.update(alternatives_evaluated=checked,legal_by_size=hist)
    trace.append(item)
    return new

def main():
    base,m=make();black,white,_,_=base
    hole={(23,3)};v={(22,3)}
    seed_B=black-v;seed_A=white|hole
    assert len(seed_B)==len(seed_A)==228
    order=lambda s:sorted(s,key=lambda u:u[0]+W*u[1])
    setup=[{x} for pair in zip(order(seed_B),order(seed_A)) for x in pair]
    state=(frozenset(),frozenset(),True,1)
    for p in setup:
        result=admissible(state,p)
        assert result is not None
        ns,cap,win=result
        assert len(p)==state[3]==1 and not cap and not win
        state=ns
    assert state==(seed_B,seed_A,True,1)
    entry=[]
    state=explicit(state,v,entry,'opening capture')
    assert state==(black,white,False,2)
    state=explicit(state,m[0],entry,'enter six-turn cycle')
    repeated=state
    trace=[]
    for j in [1,2,3,4,5,0]:
        state=explicit(state,m[j],trace,j)
    assert state==repeated
    assert [x['placed'] for x in trace]==[50,207,2,51,207,2]
    assert [x['captured'] for x in trace]==[206,4,50,206,4,49]
    data=dict(board=[W,H],indices='zero based, x + 41*y',initial_turn='Black',opening=[list_xy(p)[0] for p in setup],entry=entry,
              repeated_state=dict(black_mask=bit(state[0]),white_mask=bit(state[1]),black=state[2],allowance=state[3]),cycle=trace,
              prefix_moves=458,cycle_length=6)
    out=Path(__file__).with_name('certificate.json')
    out.write_text(json.dumps(data,indent=2)+'\n')
    print('verified 456 no-capture singletons, one Black capture, one White entry move, and a closed six-turn cycle')
    for e in trace:print(e['phase'],e['allowance'],e['placed'],e['captured'],e.get('legal_by_size','full allowance'),e.get('alternatives_evaluated',''))
    print('certificate sha256',hashlib.sha256(out.read_bytes()).hexdigest())
if __name__=='__main__':main()
