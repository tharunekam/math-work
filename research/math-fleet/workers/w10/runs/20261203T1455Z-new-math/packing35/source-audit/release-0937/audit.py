"""Audit square coverage, hole counters, and every catalog clause against geometric data."""
from collections import defaultdict
from itertools import combinations
from endpoint import QUADS,P

def shape(tile):
    row,col,pr,pc=tile
    er,ec=row+pr,col+pc
    dr=1 if pr==0 else -1
    dc=1 if pc==0 else -1
    return frozenset(((er,ec),(er+dr,ec),(er+2*dr,ec),(er,ec+dc),(er,ec+2*dc)))

def legal_centred(forced):
    all_tiles=set()
    for r in range(1,34):
        for c in range(1,34):
            for i in (-1,1):
                for j in (-1,1):
                    s=frozenset(((r+i,c+j),(r,c+j),(r-i,c+j),(r+i,c),(r+i,c-j)))
                    if not s.isdisjoint(forced):
                        all_tiles.add(s)
    return all_tiles

def check_encoding(label,data,table):
    tiles,ids,end,clauses,groups,caps=data
    forced=set().union(*groups)
    assert set(ids)==forced
    footprints=[shape(t) for t in tiles]
    assert len(set(footprints))==len(tiles) and set(footprints)==legal_centred(forced)
    incidence=defaultdict(list)
    for i,sh in enumerate(footprints,1):
        for cell in sh:
            incidence[cell].append(i)
    for cell,i in ids.items():
        incidence[cell].append(i)
    pointer=0
    def take(expected):
        nonlocal pointer
        assert clauses[pointer]==list(expected),(label,pointer)
        pointer+=1
    for cell,options in sorted(incidence.items()):
        if cell in forced:
            take(options)
        for i,j in combinations(options,2):
            take((-i,-j))
    if label in ('A0-proof','A2-proof'):
        empty=set(P[int(label[1])])
        for p in sorted(empty):
            take((ids[p],))
        for p in sorted(QUADS[0]-empty):
            take((-ids[p],))
    next_var=len(tiles)+len(ids)
    for group,cap in zip(groups,caps):
        if cap>=len(group):
            continue
        assert cap>0
        old=next_var
        for stage,cell in enumerate(sorted(group)):
            v=ids[cell]
            first=old+stage*cap+1
            take((-v,first))
            if stage:
                for k in range(cap):
                    take((-(first-cap+k),first+k))
                for k in range(1,cap):
                    take((-v,-(first-cap+k-1),first+k))
                take((-v,-(first-1)))
        next_var+=len(group)*cap
    def norm(clause):
        return tuple(sorted(clause))
    remaining=set(map(norm,clauses[pointer:]))
    assert len(remaining)==len(clauses)-pointer
    expected=set()
    if label=='catalog-proof':
        for code in table:
            loc={divmod(x,64) for x in code}
            blocked=[-ids[q] for q in loc]
            if len(code)==2:
                blocked.extend(ids[q] for q in forced-loc)
            expected.add(norm(blocked))
    elif label in ('A0-proof','A2-proof','B-proof'):
        for q,(group,cap) in enumerate(zip(groups,caps)):
            if cap>3 or (q==0 and label.startswith('A')):
                continue
            alphabet=[]
            member=defaultdict(list)
            for code in table:
                if len(code)!=cap:
                    continue
                loc=[]
                for x in code:
                    rr,cc=divmod(x,64)
                    loc.append((rr if q<2 else 34-rr,cc if q%2==0 else 34-cc))
                next_var+=1
                alphabet.append(next_var)
                for cell in loc:
                    member[cell].append(next_var)
                    expected.add(norm((-next_var,ids[cell])))
            expected.add(norm(alphabet))
            for cell in group:
                expected.add(norm([-ids[cell]]+member[cell]))
    assert next_var==end and expected==remaining,(label,len(expected),len(remaining))
    return len(footprints)

def check_local_controls(records,table):
    assert [item[0] for item in records]==table
    square={(r,c) for r in range(17) for c in range(17)}
    for codes,placements in records:
        used=set()
        for x,y,hx,hy in placements:
            assert hx in (-1,1) and hy in (-1,1)
            tile={(y,x),(y,x+hx),(y,x+2*hx),(y+hy,x),(y+2*hy,x)}
            assert len(tile)==5 and all(r in range(19) and c in range(19) for r,c in tile)
            assert not tile.isdisjoint(square) and used.isdisjoint(tile)
            used.update(tile)
        assert square-used=={divmod(k,64) for k in codes}
    assert sum(len(x)==2 for x in table)==4 and sum(len(x)==3 for x in table)==658
    assert len({frozenset(x) for x in table})==662

def check_old_controls(data):
    for key,groups,caps in [
        ('depth11-22',[{(r,c) for r in range(11) for c in col} for col in
                        (range(17),range(18,35),[17])],[2,2,3]),
        ('pair17-2-3-c0',[{(r,c) for r in range(17) for c in col} for col in
                           (range(17),range(18,35),[17])],[2,3,0])]:
        used=set()
        for tile in data[key]['tiles']:
            s=shape(tile)
            assert len(s)==5 and s.isdisjoint(used)
            assert all(0<=r<35 and 0<=c<35 for r,c in s)
            used.update(s)
        assert [len(g-used) for g in groups]==caps
        assert [set(map(tuple,h)) for h in data[key]['holes_by_group']]==[g-used for g in groups]

def check_global_controls(records):
    values=[]
    for record in records:
        occupied=set()
        for r,c,i,j in record['tiles']:
            assert i in (-1,1) and j in (-1,1)
            cells={(r+i,c+j),(r,c+j),(r-i,c+j),(r+i,c),(r+i,c-j)}
            assert len(cells)==5 and occupied.isdisjoint(cells)
            assert all(0<=y<35 and 0<=x<35 for y,x in cells)
            occupied.update(cells)
        holes={(r,c) for r in range(35) for c in range(35)}-occupied
        assert holes==set(map(tuple,record['holes'])) and len(holes)==20
        assert len(record['tiles'])==241
        q=tuple(len(holes&region) for region in QUADS)
        cross=sum(r==17 or c==17 for r,c in holes)
        values.append((q,cross))
    assert values==[((3,5,4,6),2),((4,6,3,5),2)]
