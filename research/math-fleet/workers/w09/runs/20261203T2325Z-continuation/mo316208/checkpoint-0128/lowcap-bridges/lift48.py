"""Verify the explicit +48 subdivision for every m>=2 using finite periodic identities."""
from fractions import Fraction
from itertools import pairwise
import json
from random import Random
from verify import HERE, PACKET, SMALL_IN, SMALL_OUT

# Each row is (strand, spatially lower end, spatially higher end, fresh word).
# The high end precedes the low end in directed order on downward strands.
SEAMS = (
    ('down0.0',0,30,(30,12,18,24,54,36,42,48)),
    ('down0.1',2,8,(8,38,20,26,32,62,44,50)),
    ('down0.2',-8,22,(22,4,10,16,46,28,34,40)),
    ('down1.0',-3,17,(17,13,33,29,49,45)),
    ('down1.1',9,5,(5,25,21,41,37,57)),
    ('up3.0',3,39,(39,51)),
    ('up3.1',-1,11,(11,47)),
    ('up3.2',7,19,(19,55)),
    ('up3.3',15,27,(27,63)),
    ('up3.4',-13,23,(23,35)),
    ('up3.5',-5,31,(31,43)),
)
FIRST = {w%48:w for name,x,y,word in SEAMS for w in word}


def move(z):
    return z+48 if z>=FIRST[z%48] else z


def bulk(start,stop):
    return {(8*j+a,8*j+b) for j in range(start,stop) for a,b in PACKET}


def rules():
    insert={}
    for label,low,high,word in SEAMS:
        assert word[0]==high
        if label.startswith('up'):
            insert[low,high]=word
        else:
            insert[high,low]=tuple(reversed(word))
    return insert


INSERT=rules()


def stretch_edge(x,y):
    return list(pairwise((move(x),*INSERT.get((x,y),()),move(y))))


def check_symbolic():
    fresh=[w for _,_,_,word in SEAMS for w in word]
    assert len(set(fresh))==len(FIRST)==len(fresh)==48
    # Any j<0 is j0-6k with -6<=j0<=-1. Its labels lie below the
    # same threshold, since z->z-48 does not change z modulo 48.
    for x,y in bulk(-6,0):
        assert move(x)==x and move(y)==y
    # Any j>=3 is j0+6k with 3<=j0<=8. All its endpoints move by 48.
    for x,y in bulk(3,9):
        assert move(x)==x+48 and move(y)==y+48
    core=bulk(0,3)
    assert set(INSERT)<=core
    stretched=[e for x,y in core for e in stretch_edge(x,y)]
    assert len(set(stretched))==len(stretched)==72
    assert set(stretched)==bulk(0,9)
    # Therefore stretching the first three packets gives nine packets,
    # and every later packet is simply translated to packet j+6.
    for t in range(30,38):
        assert all(move(x-t)==x-t for x in (*SMALL_IN,*SMALL_OUT))
        assert min(t+w for w in fresh)>0
    return len(INSERT),len(core),len(stretched)


def synthetic_path(edges,n,rng):
    graph=dict(edges);heads=set(range(1,n+1))-set(graph.values())
    paths=[]
    for v in sorted(heads):
        p=[v]
        while v in graph:
            v=graph[v];p.append(v)
        paths.append(p)
    assert sum(map(len,paths))==n
    # A provisional upper completion connects the paths in some order. The
    # only property used here is incidence: all seven low bridge ends go high.
    for _ in range(10000):
        rng.shuffle(paths)
        if paths[0][0] in SMALL_IN or paths[-1][-1] in SMALL_OUT:continue
        if any(a[-1] in SMALL_OUT and b[0] in SMALL_IN for a,b in pairwise(paths)):continue
        additions=[(a[-1],b[0]) for a,b in pairwise(paths)]
        return [v for p in paths for v in p],additions
    raise AssertionError('no provisional ordering')


def check_words(t,c,m,row,rng):
    n=t+c+8*m
    low={tuple(e) for e in row['edges']}
    base={(t+x,t+y) for x,y in bulk(0,m+1)}
    old,extra=synthetic_path(base|low,n,rng)
    for x,y in low:
        assert (move(x-t),move(y-t))==(x-t,y-t)
    def relocated(x):
        return x if x in (*SMALL_IN,*SMALL_OUT) else x+48
    for edge in extra:
        assert all(t+move(x-t)==relocated(x) for x in edge)
    cap2={(relocated(x),relocated(y)) for x,y in extra}
    new=[t+move(old[0]-t)]
    for x,y in pairwise(old):
        new.extend(t+w for w in INSERT.get((x-t,y-t),()))
        new.append(t+move(y-t))
    assert len(new)==n+48 and set(new)==set(range(1,n+49))
    assert set(pairwise(new))==low|cap2|{(t+x,t+y) for x,y in bulk(0,m+7)}
    assert (new[0],new[-1])==(old[0]+48,old[-1]+48)
    return len(extra)


def main():
    num,original,unfolded=check_symbolic()
    print(f'{num} local edge replacements take {original} edges to {unfolded} exactly; both half-line threshold checks passed.')
    cert=json.loads((HERE/'certificates.json').read_text());rng=Random(316208)
    count=0;checks=0
    for t,rows in cert.items():
        for m in range(2,9):
            c=(24,45,64,97)[m%4]
            for row in rows:
                check_words(int(t),c,m,row,rng);count+=1
            for j in range(m+1,m+7):
                assert sum((Fraction(1,(int(t)+8*j+a)**2-(int(t)+8*j+b)**2) for a,b in PACKET),Fraction())==0
                checks+=1
    print(f'{count} provisional Hamiltonian words with seven designated bridge ends lifted exactly, {checks} added packets had zero exact rational sum.')

if __name__=='__main__':main()
